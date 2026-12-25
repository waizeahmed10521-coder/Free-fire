import * as THREE from 'three';
import { RoomEnvironment } from 'three/addons/environments/RoomEnvironment.js';
import { soundEngine } from './audio';
import {
  createCargoPlaneMesh,
  createCharacterModel,
  createGlooWallMesh,
  type CharacterRig,
} from './models';
import { createProceduralTextures, type ProceduralTextureSet } from './textures';
import {
  BOT_NAMES,
  CHARACTERS,
  LANDMARKS,
  WEAPONS,
  type CharacterId,
  type DamageNumber,
  type GameMode,
  type GamePhase,
  type HudSnapshot,
  type KillFeedEntry,
  type NearbyLootPrompt,
  type RadarBlip,
  type WeaponId,
  type WeaponSlotState,
} from './types';
import {
  buildBermudaWorld,
  groundHeightAt,
  ISLAND_RADIUS,
  type BermudaWorld,
} from './world';

interface LootItem {
  id: string;
  kind: 'weapon' | 'medkit' | 'gloo' | 'vest' | 'helmet' | 'airdrop';
  weaponId?: WeaponId;
  level?: number;
  label: string;
  sublabel: string;
  x: number;
  y: number;
  z: number;
  mesh: THREE.Group;
  collected: boolean;
  isAirdrop?: boolean;
  descending?: boolean;
}

interface GlooWallEntity {
  id: string;
  group: THREE.Group;
  hitMesh: THREE.Mesh;
  x: number;
  y: number;
  z: number;
  yaw: number;
  hp: number;
  maxHp: number;
}

interface BotEntity {
  id: string;
  name: string;
  rig: CharacterRig;
  x: number;
  y: number;
  z: number;
  vy: number;
  yaw: number;
  hp: number;
  maxHp: number;
  vestLevel: number;
  helmetLevel: number;
  weaponId: WeaponId;
  glooWalls: number;
  alive: boolean;
  aiState: 'roam' | 'engage' | 'zone' | 'cover';
  targetPos: THREE.Vector3;
  fireCooldown: number;
  strafeDir: number;
  strafeTimer: number;
  lastFiredTime: number;
  taggedUntil: number;
  animPhase: number;
  muzzleFlashTimer: number;
}

interface TracerBeam {
  mesh: THREE.Mesh;
  life: number;
  maxLife: number;
}

interface ParticleBurst {
  mesh: THREE.Mesh;
  vel: THREE.Vector3;
  life: number;
  maxLife: number;
  gravity: number;
}

export interface EngineCallbacks {
  onHudUpdate: (snapshot: HudSnapshot) => void;
  onDamageNumber: (dmg: DamageNumber) => void;
  onMatchEnd: (result: {
    victory: boolean;
    placement: number;
    kills: number;
    headshots: number;
    damageDealt: number;
    survivalTime: number;
    mode: GameMode;
  }) => void;
}

// Reusable math objects (zero GC in render loop)
const _v1 = new THREE.Vector3();
const _v2 = new THREE.Vector3();
const _v3 = new THREE.Vector3();
const _raycaster = new THREE.Raycaster();
const _ndcCenter = new THREE.Vector2(0, 0);

function detectSoftwareGl(): boolean {
  try {
    const gl = document.createElement('canvas').getContext('webgl2');
    if (!gl) return true;
    const ext = gl.getExtension('WEBGL_debug_renderer_info');
    const param = ext ? ext.UNMASKED_RENDERER_WEBGL : gl.RENDERER;
    const gpu = String(gl.getParameter(param));
    gl.getExtension('WEBGL_lose_context')?.loseContext();
    return /SwiftShader|llvmpipe|softpipe|Software|Basic Render/i.test(gpu);
  } catch {
    return true;
  }
}

export class FreeFireEngine {
  private container: HTMLElement;
  private callbacks: EngineCallbacks;
  private isSoftwareGl: boolean;
  private renderer: THREE.WebGLRenderer;
  private scene: THREE.Scene;
  private camera: THREE.PerspectiveCamera;
  private textures: ProceduralTextureSet;
  private world: BermudaWorld;
  private cargoPlane: THREE.Group;
  private planeProgress = 0;
  private planeActive = false;
  private airdropDropped = false;

  // Loop management
  private frameId = 0;
  private disposed = false;
  private lastTimestamp = 0;
  private hudEmitAccum = 0;

  // Game State
  private phase: GamePhase = 'lobby';
  private mode: GameMode = 'bermuda';
  private selectedChar: CharacterId = 'kelly';

  // Player state
  private playerRig: CharacterRig;
  private px = 0;
  private py = 2;
  private pz = 14;
  private pvx = 0;
  private pvy = 0;
  private pvz = 0;
  private pYaw = 0;
  private pPitch = -0.06;
  private onGround = true;
  private parachuteOpen = false;
  private hp = 200;
  private maxHp = 200;
  private ep = 25;
  private maxEp = 200;
  private vestLevel = 1;
  private vestDurability = 100;
  private helmetLevel = 1;
  private kills = 0;
  private headshots = 0;
  private damageDealt = 0;
  private survivalTime = 0;
  private placement = 1;
  private totalCombatants = 20;

  // Clash squad state
  private clashRound = 1;
  private clashWins = 0;
  private clashLosses = 0;

  // Weapons & Equipment
  private slots: (WeaponSlotState | null)[] = [null, null, null];
  private activeSlot = 0;
  private fireCooldown = 0;
  private reloading = false;
  private reloadTimer = 0;
  private reloadDuration = 1.8;
  private glooWalls = 2;
  private medkits = 2;
  private healing = false;
  private healTimer = 0;
  private healDuration = 2.6;
  private playerMuzzleFlashTimer = 0;
  private playerAnimPhase = 0;

  // Camera smoothing
  private camPos = new THREE.Vector3(0, 6, 22);
  private camLook = new THREE.Vector3(0, 2, 14);
  private currentFov = 64;
  private recoilKick = 0;
  private lobbyOrbitAngle = 0;

  // Input state
  private keys = new Set<string>();
  private pointerLocked = false;
  private mouseDownLeft = false;
  private mouseDownRight = false;
  private adsToggle = false;
  private crouchToggle = false;
  private isDraggingLook = false;
  private lastDragX = 0;
  private lastDragY = 0;
  private fireRequestedOnce = false;

  // Dynamic entities
  private dynamicGroup = new THREE.Group();
  private bots: BotEntity[] = [];
  private lootItems: LootItem[] = [];
  private glooEntities: GlooWallEntity[] = [];
  private tracers: TracerBeam[] = [];
  private particles: ParticleBurst[] = [];

  // Safe zone state
  private zonePhase = 1;
  private zoneTimer = 28;
  private zoneShrinking = false;
  private zoneCurrent = { x: 0, z: 0, radius: 132 };
  private zoneStart = { x: 0, z: 0, radius: 132 };
  private zoneNext = { x: 0, z: 0, radius: 78 };
  private zoneShrinkDuration = 26;
  private zoneShrinkElapsed = 0;
  private zoneDamageAccum = 0;

  // HUD feedback
  private killFeed: KillFeedEntry[] = [];
  private killFeedCounter = 1;
  private damageNumCounter = 1;
  private announcement: string | null = null;
  private announcementTimer = 0;
  private hitMarker: 'none' | 'body' | 'head' | 'kill' = 'none';
  private hitMarkerTimer = 0;
  private damageFlash = 0;
  private damageDirectionDeg: number | null = null;
  private nearbyLoot: NearbyLootPrompt | null = null;
  private nearbyLootRef: LootItem | null = null;

  // Shared tracer/particle geometries
  private tracerGeo = new THREE.CylinderGeometry(0.025, 0.025, 1, 5);
  private particleGeo = new THREE.BoxGeometry(0.18, 0.18, 0.18);

  // Bound event listeners
  private onResizeBound: () => void;
  private onKeyDownBound: (e: KeyboardEvent) => void;
  private onKeyUpBound: (e: KeyboardEvent) => void;
  private onMouseMoveBound: (e: MouseEvent) => void;
  private onMouseDownBound: (e: MouseEvent) => void;
  private onMouseUpBound: (e: MouseEvent) => void;
  private onContextMenuBound: (e: MouseEvent) => void;
  private onPointerLockChangeBound: () => void;
  private onWheelBound: (e: WheelEvent) => void;

  constructor(container: HTMLElement, callbacks: EngineCallbacks) {
    this.container = container;
    this.callbacks = callbacks;
    this.isSoftwareGl = detectSoftwareGl();

    this.renderer = new THREE.WebGLRenderer({
      antialias: !this.isSoftwareGl,
      powerPreference: 'high-performance',
    });
    this.renderer.outputColorSpace = THREE.SRGBColorSpace;
    this.renderer.toneMapping = THREE.ACESFilmicToneMapping;
    this.renderer.toneMappingExposure = 1.08;
    this.renderer.setPixelRatio(this.isSoftwareGl ? 1 : Math.min(window.devicePixelRatio, 2));
    this.renderer.shadowMap.enabled = !this.isSoftwareGl;
    this.renderer.shadowMap.type = THREE.PCFSoftShadowMap;

    const w = container.clientWidth || window.innerWidth;
    const h = container.clientHeight || window.innerHeight;
    this.renderer.setSize(w, h);
    container.innerHTML = '';
    container.appendChild(this.renderer.domElement);

    // WebGL context loss guard
    this.renderer.domElement.addEventListener('webglcontextlost', (e) => {
      e.preventDefault();
    });

    this.scene = new THREE.Scene();
    this.scene.background = new THREE.Color(0x7cc4e8);
    this.scene.fog = new THREE.FogExp2(0x8ecae6, 0.0044);

    // Mandatory studio environment reflections (RoomEnvironment) on all devices
    const pmrem = new THREE.PMREMGenerator(this.renderer);
    this.scene.environment = pmrem.fromScene(new RoomEnvironment(), 0.04).texture;
    pmrem.dispose();

    this.camera = new THREE.PerspectiveCamera(64, w / h, 0.25, 520);

    // Warm tropical sun + cool sky/ground HemisphereLight + subtle rim fill
    const hemi = new THREE.HemisphereLight(0xbbe6ff, 0x5c5342, 0.72);
    hemi.position.set(0, 80, 0);
    this.scene.add(hemi);

    const sun = new THREE.DirectionalLight(0xfff1d6, 1.45);
    sun.position.set(68, 96, 54);
    sun.castShadow = !this.isSoftwareGl;
    sun.shadow.mapSize.width = 2048;
    sun.shadow.mapSize.height = 2048;
    const d = 115;
    sun.shadow.camera.left = -d;
    sun.shadow.camera.right = d;
    sun.shadow.camera.top = d;
    sun.shadow.camera.bottom = -d;
    sun.shadow.camera.near = 10;
    sun.shadow.camera.far = 260;
    sun.shadow.bias = -0.0005;
    sun.shadow.normalBias = 0.02;
    this.scene.add(sun);

    const rimLight = new THREE.DirectionalLight(0x93c5fd, 0.35);
    rimLight.position.set(-70, 45, -60);
    this.scene.add(rimLight);

    // Procedural Textures & Bermuda Island World
    this.textures = createProceduralTextures(this.renderer);
    this.world = buildBermudaWorld(this.textures, this.isSoftwareGl);
    this.scene.add(this.world.group);
    this.scene.add(this.dynamicGroup);

    // Cargo Plane for Parachute Drop & Airdrops
    this.cargoPlane = createCargoPlaneMesh();
    this.cargoPlane.visible = false;
    this.scene.add(this.cargoPlane);

    // Create Player Rig
    this.playerRig = createCharacterModel(this.selectedChar, this.textures.contactShadow, 'player', false);
    this.scene.add(this.playerRig.root);
    this.setupLobbyShowcase();

    if (!this.isSoftwareGl) {
      this.renderer.compile(this.scene, this.camera);
    }

    // Bind listeners
    this.onResizeBound = () => this.handleResize();
    this.onKeyDownBound = (e) => this.handleKeyDown(e);
    this.onKeyUpBound = (e) => this.handleKeyUp(e);
    this.onMouseMoveBound = (e) => this.handleMouseMove(e);
    this.onMouseDownBound = (e) => this.handleMouseDown(e);
    this.onMouseUpBound = (e) => this.handleMouseUp(e);
    this.onContextMenuBound = (e) => e.preventDefault();
    this.onPointerLockChangeBound = () => this.handlePointerLockChange();
    this.onWheelBound = (e) => this.handleWheel(e);

    window.addEventListener('resize', this.onResizeBound);
    window.addEventListener('keydown', this.onKeyDownBound);
    window.addEventListener('keyup', this.onKeyUpBound);
    window.addEventListener('mousemove', this.onMouseMoveBound);
    this.renderer.domElement.addEventListener('mousedown', this.onMouseDownBound);
    window.addEventListener('mouseup', this.onMouseUpBound);
    this.renderer.domElement.addEventListener('contextmenu', this.onContextMenuBound);
    document.addEventListener('pointerlockchange', this.onPointerLockChangeBound);
    window.addEventListener('wheel', this.onWheelBound, { passive: true });

    this.lastTimestamp = performance.now();
    this.emitHud();
    this.tick();
  }

  public setCharacter(charId: CharacterId): void {
    if (this.selectedChar === charId) return;
    this.selectedChar = charId;
    this.scene.remove(this.playerRig.root);
    this.playerRig = createCharacterModel(charId, this.textures.contactShadow, 'player', false);
    this.scene.add(this.playerRig.root);
    if (this.phase === 'lobby') {
      this.setupLobbyShowcase();
    } else {
      this.playerRig.root.position.set(this.px, this.py, this.pz);
      this.playerRig.setArmorVisual(this.vestLevel, this.helmetLevel);
      const slot = this.slots[this.activeSlot];
      if (slot) this.playerRig.setWeapon(slot.weaponId);
    }
  }

  public startMatch(mode: GameMode, charId: CharacterId): void {
    soundEngine.unlock();
    this.mode = mode;
    this.setCharacter(charId);
    this.clearDynamicEntities();
    this.resetBarrels();

    const charDef = CHARACTERS[charId];
    this.hp = 200;
    this.maxHp = 200;
    this.ep = charDef.startEp;
    this.maxEp = 200;
    this.kills = 0;
    this.headshots = 0;
    this.damageDealt = 0;
    this.survivalTime = 0;
    this.killFeed = [];
    this.reloading = false;
    this.healing = false;
    this.adsToggle = false;
    this.crouchToggle = false;
    this.damageFlash = 0;
    this.hitMarker = 'none';
    this.keys.clear();
    this.mouseDownLeft = false;
    this.mouseDownRight = false;

    if (mode === 'clash') {
      this.clashRound = 1;
      this.clashWins = 0;
      this.clashLosses = 0;
      this.startClashRound();
      return;
    }

    // === BERMUDA CLASSIC ===
    this.totalCombatants = 20;
    this.placement = 20;
    this.vestLevel = 1;
    this.vestDurability = 100;
    this.helmetLevel = 1;
    this.glooWalls = 3;
    this.medkits = 2;

    this.slots = [
      { weaponId: 'm4a1', ammoInMag: WEAPONS.m4a1.magSize, reserveAmmo: 120 },
      { weaponId: 'mp40', ammoInMag: WEAPONS.mp40.magSize, reserveAmmo: 112 },
      { weaponId: 'deagle', ammoInMag: WEAPONS.deagle.magSize, reserveAmmo: 42 },
    ];
    this.activeSlot = 0;
    this.playerRig.setWeapon('m4a1');
    this.playerRig.setArmorVisual(this.vestLevel, this.helmetLevel);

    // Parachute Drop starting high over Bermuda Island
    this.px = (Math.random() - 0.5) * 28;
    this.pz = 22 + (Math.random() - 0.5) * 20;
    this.py = groundHeightAt(this.px, this.pz) + 92;
    this.pvx = 0;
    this.pvy = -12;
    this.pvz = 0;
    this.pYaw = 0;
    this.pPitch = -0.35;
    this.onGround = false;
    this.parachuteOpen = false;
    this.phase = 'parachute';

    // Fly C-130 Cargo Plane overhead
    this.planeActive = true;
    this.planeProgress = 0.25;
    this.airdropDropped = true; // First flyby is drop plane
    this.cargoPlane.visible = true;

    // Safe zone setup
    this.zonePhase = 1;
    this.zoneCurrent = { x: 0, z: 0, radius: 132 };
    this.zoneStart = { x: 0, z: 0, radius: 132 };
    const nextAngle = Math.random() * Math.PI * 2;
    const nextDist = 12 + Math.random() * 20;
    this.zoneNext = {
      x: Math.cos(nextAngle) * nextDist,
      z: Math.sin(nextAngle) * nextDist,
      radius: 74,
    };
    this.zoneTimer = 26;
    this.zoneShrinking = false;
    this.zoneShrinkElapsed = 0;
    this.updateZoneVisuals();

    this.spawnIslandLoot();
    this.spawnBots(19, false);
    this.showAnnouncement('BERMUDA DROP — STEER TO LANDMARK & SURVIVE', 3.5);
    this.requestPointerLockSafe();
    this.emitHud();
  }

  private startClashRound(): void {
    this.clearDynamicEntities();
    this.resetBarrels();

    const charDef = CHARACTERS[this.selectedChar];
    this.hp = 200;
    this.ep = Math.max(50, charDef.startEp);
    this.vestLevel = 2;
    this.vestDurability = 150;
    this.helmetLevel = 2;
    this.glooWalls = 4;
    this.medkits = 2;
    this.reloading = false;
    this.healing = false;

    const primaryWeapon: WeaponId = this.clashRound >= 3 ? 'ak47' : 'm4a1';
    const closeWeapon: WeaponId = this.clashRound >= 2 ? 'm1887' : 'mp40';
    this.slots = [
      { weaponId: primaryWeapon, ammoInMag: WEAPONS[primaryWeapon].magSize, reserveAmmo: 150 },
      { weaponId: closeWeapon, ammoInMag: WEAPONS[closeWeapon].magSize, reserveAmmo: 64 },
      { weaponId: 'deagle', ammoInMag: WEAPONS.deagle.magSize, reserveAmmo: 42 },
    ];
    this.activeSlot = 0;
    this.playerRig.setWeapon(primaryWeapon);
    this.playerRig.setArmorVisual(this.vestLevel, this.helmetLevel);
    this.playerRig.parachuteGroup.visible = false;

    this.px = 0;
    this.pz = 24;
    this.py = groundHeightAt(this.px, this.pz);
    this.pYaw = 0;
    this.pPitch = -0.04;
    this.onGround = true;
    this.parachuteOpen = false;
    this.phase = 'playing';

    this.totalCombatants = 5;
    this.zonePhase = 1;
    this.zoneCurrent = { x: 0, z: 2, radius: 42 };
    this.zoneStart = { x: 0, z: 2, radius: 42 };
    this.zoneNext = { x: 0, z: 2, radius: 14 };
    this.zoneTimer = 22;
    this.zoneShrinking = false;
    this.zoneShrinkElapsed = 0;
    this.updateZoneVisuals();

    this.spawnBots(4, true);
    this.showAnnouncement(`CLASH SQUAD — ROUND ${this.clashRound}`, 2.6);
    this.requestPointerLockSafe();
    this.emitHud();
  }

  public returnToLobby(): void {
    this.exitPointerLockSafe();
    this.clearDynamicEntities();
    this.phase = 'lobby';
    this.cargoPlane.visible = false;
    this.planeActive = false;
    this.setupLobbyShowcase();
    this.emitHud();
  }

  public togglePause(): void {
    if (this.phase === 'playing' || this.phase === 'parachute') {
      this.phase = 'paused';
      this.exitPointerLockSafe();
      this.emitHud();
    } else if (this.phase === 'paused') {
      this.phase = this.onGround ? 'playing' : 'parachute';
      this.requestPointerLockSafe();
      this.emitHud();
    }
  }

  public resumeGame(): void {
    if (this.phase === 'paused') {
      this.phase = this.onGround ? 'playing' : 'parachute';
      this.requestPointerLockSafe();
      this.emitHud();
    }
  }

  public requestPointerLockSafe(): void {
    try {
      if (document.pointerLockElement !== this.renderer.domElement) {
        this.renderer.domElement.requestPointerLock?.();
      }
    } catch {
      // ignore iframe restrictions
    }
  }

  private exitPointerLockSafe(): void {
    try {
      if (document.pointerLockElement) {
        document.exitPointerLock?.();
      }
    } catch {
      // ignore
    }
  }

  // Public HUD Action Triggers (for touch/mouse button play as well as keyboard)
  public switchSlot(idx: number): void {
    if (this.phase !== 'playing') return;
    if (idx < 0 || idx >= this.slots.length || !this.slots[idx]) return;
    if (idx === this.activeSlot) return;
    this.activeSlot = idx;
    this.reloading = false;
    this.adsToggle = false;
    this.playerRig.setWeapon(this.slots[idx]!.weaponId);
    soundEngine.playPickup();
    this.emitHud();
  }

  public triggerReload(): void {
    if (this.phase !== 'playing' || this.reloading) return;
    const slot = this.slots[this.activeSlot];
    if (!slot) return;
    const def = WEAPONS[slot.weaponId];
    if (slot.ammoInMag >= def.magSize || slot.reserveAmmo <= 0) return;
    this.reloading = true;
    this.reloadDuration = def.reloadTime;
    this.reloadTimer = 0;
    this.healing = false;
    soundEngine.playReload();
    this.emitHud();
  }

  public deployGlooWall(): void {
    if (this.phase !== 'playing' || this.glooWalls <= 0) return;
    this.glooWalls--;

    const dist = 3.6;
    const gx = this.px - Math.sin(this.pYaw) * dist;
    const gz = this.pz - Math.cos(this.pYaw) * dist;
    const gy = groundHeightAt(gx, gz);
    this.spawnGlooWallAt(gx, gy, gz, this.pYaw);
    soundEngine.playGlooDeploy();
    this.emitHud();
  }

  public startMedkit(): void {
    if (this.phase !== 'playing' || this.healing || this.medkits <= 0 || this.hp >= this.maxHp) return;
    this.healing = true;
    this.healTimer = 0;
    this.reloading = false;
    this.emitHud();
  }

  public toggleAds(): void {
    if (this.phase !== 'playing') return;
    this.adsToggle = !this.adsToggle;
    this.emitHud();
  }

  public interactNearbyLoot(): void {
    if (this.phase !== 'playing' || !this.nearbyLootRef || this.nearbyLootRef.collected) return;
    const item = this.nearbyLootRef;
    if (item.kind === 'weapon' && item.weaponId) {
      const def = WEAPONS[item.weaponId];
      // Put in empty slot or replace active primary slot (0 or 1)
      let targetIdx = this.slots.findIndex((s) => s === null);
      if (targetIdx === -1) {
        targetIdx = this.activeSlot <= 1 ? this.activeSlot : 0;
      }
      this.slots[targetIdx] = {
        weaponId: item.weaponId,
        ammoInMag: def.magSize,
        reserveAmmo: def.magSize * 4,
      };
      this.activeSlot = targetIdx;
      this.reloading = false;
      this.playerRig.setWeapon(item.weaponId);
      this.collectLootEntity(item);
      soundEngine.playPickup();
      this.showAnnouncement(`EQUIPPED ${def.name}`, 1.4);
      this.emitHud();
    } else if (item.kind === 'airdrop') {
      // Legendary Airdrop Loot: AWM + Level 3 Vest + Helmet + 3 Gloo Walls + 2 Medkits!
      const awmDef = WEAPONS.awm;
      const targetIdx = this.activeSlot <= 1 ? this.activeSlot : 0;
      this.slots[targetIdx] = {
        weaponId: 'awm',
        ammoInMag: awmDef.magSize,
        reserveAmmo: 25,
      };
      this.activeSlot = targetIdx;
      this.playerRig.setWeapon('awm');
      this.vestLevel = 3;
      this.vestDurability = 200;
      this.helmetLevel = 3;
      this.playerRig.setArmorVisual(3, 3);
      this.glooWalls = Math.min(8, this.glooWalls + 3);
      this.medkits = Math.min(6, this.medkits + 2);
      this.ep = Math.min(this.maxEp, this.ep + 80);
      this.collectLootEntity(item);
      soundEngine.playPickup();
      this.showAnnouncement('AIRDROP CLAIMED: AWM + LV.3 ARMOR + 3 GLOO WALLS', 3.0);
      this.emitHud();
    }
  }

  public deployParachuteEarly(): void {
    if (this.phase === 'parachute' && !this.parachuteOpen) {
      this.parachuteOpen = true;
      this.playerRig.parachuteGroup.visible = true;
      soundEngine.playPickup();
    }
  }

  public triggerFirePulse(): void {
    soundEngine.unlock();
    this.fireRequestedOnce = true;
  }

  private setupLobbyShowcase(): void {
    this.px = 0;
    this.pz = 6;
    this.py = groundHeightAt(this.px, this.pz);
    this.pYaw = 0;
    this.playerRig.root.position.set(this.px, this.py, this.pz);
    this.playerRig.root.rotation.set(0, Math.PI, 0);
    this.playerRig.parachuteGroup.visible = false;
    this.playerRig.setWeapon('ak47');
    this.playerRig.setArmorVisual(2, 0);
    this.world.safeZoneWall.scale.set(132, 1, 132);
    this.world.safeZoneWall.position.set(0, 44, 0);
    this.world.nextZoneRing.visible = false;
  }

  private clearDynamicEntities(): void {
    while (this.dynamicGroup.children.length > 0) {
      this.dynamicGroup.remove(this.dynamicGroup.children[0]);
    }
    this.bots = [];
    this.lootItems = [];
    this.glooEntities = [];
    this.tracers = [];
    this.particles = [];
    this.nearbyLoot = null;
    this.nearbyLootRef = null;
  }

  private resetBarrels(): void {
    for (const b of this.world.barrels) {
      b.hp = 45;
      b.exploded = false;
      b.mesh.visible = true;
    }
  }

  private spawnGlooWallAt(x: number, y: number, z: number, yaw: number): GlooWallEntity {
    const id = `gloo_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`;
    const { group, hitMesh } = createGlooWallMesh(id);
    group.position.set(x, y, z);
    group.rotation.y = yaw;
    this.dynamicGroup.add(group);
    const entity: GlooWallEntity = {
      id,
      group,
      hitMesh,
      x,
      y,
      z,
      yaw,
      hp: 280,
      maxHp: 280,
    };
    this.glooEntities.push(entity);
    return entity;
  }

  private spawnIslandLoot(): void {
    const weaponPool: WeaponId[] = ['ak47', 'm4a1', 'mp40', 'm1887', 'awm', 'ak47', 'mp40', 'm1887'];
    const spots: [number, number][] = [];

    // Guaranteed rich loot around every Bermuda landmark + central Clock Tower
    for (const lm of LANDMARKS) {
      for (let i = 0; i < 5; i++) {
        const a = (i / 5) * Math.PI * 2 + Math.random() * 0.6;
        const r = 6 + Math.random() * (lm.radius * 0.62);
        spots.push([lm.x + Math.cos(a) * r, lm.z + Math.sin(a) * r]);
      }
    }

    spots.forEach(([lx, lz], i) => {
      const ly = groundHeightAt(lx, lz);
      if (ly < 0.4) return;
      const roll = i % 5;
      if (roll === 0 || roll === 1) {
        const wId = weaponPool[i % weaponPool.length];
        this.createLootPickup('weapon', lx, ly, lz, wId);
      } else if (roll === 2) {
        this.createLootPickup('gloo', lx, ly, lz);
      } else if (roll === 3) {
        this.createLootPickup('medkit', lx, ly, lz);
      } else {
        this.createLootPickup(i % 2 === 0 ? 'vest' : 'helmet', lx, ly, lz, undefined, Math.min(3, 1 + (i % 3)));
      }
    });
  }

  private createLootPickup(
    kind: LootItem['kind'],
    x: number,
    y: number,
    z: number,
    weaponId?: WeaponId,
    level = 2,
    isAirdrop = false
  ): LootItem {
    const group = new THREE.Group();
    group.position.set(x, y, z);

    let colorHex = 0xf59e0b;
    let label = 'Supply';
    let sublabel = 'Auto-loot';

    if (kind === 'airdrop') {
      colorHex = 0xfacc15;
      label = 'Supply Airdrop';
      sublabel = 'Press E — AWM + Lv.3 Armor + Gloo';
      const crate = new THREE.Mesh(
        new THREE.BoxGeometry(1.6, 1.6, 1.6),
        new THREE.MeshStandardMaterial({ color: 0x1d4ed8, roughness: 0.45, metalness: 0.4 })
      );
      crate.position.y = 0.8;
      const stripe = new THREE.Mesh(
        new THREE.BoxGeometry(1.66, 0.35, 1.66),
        new THREE.MeshStandardMaterial({ color: 0xfacc15, roughness: 0.35, metalness: 0.5 })
      );
      stripe.position.y = 0.8;
      const beacon = new THREE.Mesh(
        new THREE.CylinderGeometry(0.16, 0.45, 55, 10, 1, true),
        new THREE.MeshBasicMaterial({
          color: 0xfacc15,
          transparent: true,
          opacity: 0.24,
          side: THREE.DoubleSide,
          depthWrite: false,
        })
      );
      beacon.position.y = 28;
      group.add(crate, stripe, beacon);
    } else {
      if (kind === 'weapon' && weaponId) {
        const w = WEAPONS[weaponId];
        colorHex = w.rarity === 'legendary' ? 0xfacc15 : w.rarity === 'epic' ? 0xa855f7 : 0xf97316;
        label = w.name;
        sublabel = `Press E to equip (${w.category})`;
      } else if (kind === 'medkit') {
        colorHex = 0x22c55e;
        label = 'Medkit';
        sublabel = '+80 HP';
      } else if (kind === 'gloo') {
        colorHex = 0x38bdf8;
        label = 'Gloo Wall x2';
        sublabel = 'Deployable cover';
      } else if (kind === 'vest') {
        colorHex = 0x3b82f6;
        label = `Lv.${level} Vest`;
        sublabel = 'Body armor';
      } else if (kind === 'helmet') {
        colorHex = 0x6366f1;
        label = `Lv.${level} Helmet`;
        sublabel = 'Head protection';
      }

      const ring = new THREE.Mesh(
        new THREE.RingGeometry(0.45, 0.62, 16),
        new THREE.MeshBasicMaterial({
          color: colorHex,
          transparent: true,
          opacity: 0.65,
          side: THREE.DoubleSide,
        })
      );
      ring.rotation.x = -Math.PI / 2;
      ring.position.y = 0.06;

      const box = new THREE.Mesh(
        new THREE.BoxGeometry(0.55, 0.36, 0.55),
        new THREE.MeshStandardMaterial({
          color: colorHex,
          emissive: colorHex,
          emissiveIntensity: 0.28,
          roughness: 0.35,
          metalness: 0.45,
        })
      );
      box.position.y = 0.48;
      group.add(ring, box);
    }

    this.dynamicGroup.add(group);
    const item: LootItem = {
      id: `loot_${Date.now()}_${Math.random().toString(36).slice(2, 6)}`,
      kind,
      weaponId,
      level,
      label,
      sublabel,
      x,
      y,
      z,
      mesh: group,
      collected: false,
      isAirdrop,
      descending: isAirdrop,
    };
    this.lootItems.push(item);
    return item;
  }

  private spawnBots(count: number, clashMode: boolean): void {
    const charIds: CharacterId[] = ['kelly', 'alok', 'hayato', 'moco'];
    const botWeapons: WeaponId[] = ['m4a1', 'ak47', 'mp40', 'm1887', 'deagle'];

    for (let i = 0; i < count; i++) {
      let bx = 0;
      let bz = 0;
      if (clashMode) {
        const spread = (i - (count - 1) / 2) * 8.5;
        bx = spread + (Math.random() - 0.5) * 3;
        bz = -22 + (Math.random() - 0.5) * 6;
      } else {
        const lm = LANDMARKS[i % LANDMARKS.length];
        const a = Math.random() * Math.PI * 2;
        const r = 10 + Math.random() * 24;
        bx = THREE.MathUtils.clamp(lm.x + Math.cos(a) * r, -104, 104);
        bz = THREE.MathUtils.clamp(lm.z + Math.sin(a) * r, -104, 104);
      }

      const by = groundHeightAt(bx, bz);
      const id = `bot_${i}`;
      const cId = charIds[i % charIds.length];
      const weaponId = botWeapons[i % botWeapons.length];
      const rig = createCharacterModel(cId, this.textures.contactShadow, id, true);
      rig.setWeapon(weaponId);
      const vLvl = clashMode ? 2 : i % 3;
      const hLvl = clashMode ? 2 : i % 2;
      rig.setArmorVisual(vLvl, hLvl);
      rig.root.position.set(bx, by, bz);
      this.dynamicGroup.add(rig.root);

      this.bots.push({
        id,
        name: BOT_NAMES[i % BOT_NAMES.length],
        rig,
        x: bx,
        y: by,
        z: bz,
        vy: 0,
        yaw: Math.random() * Math.PI * 2,
        hp: 200,
        maxHp: 200,
        vestLevel: vLvl,
        helmetLevel: hLvl,
        weaponId,
        glooWalls: clashMode ? 2 : 1,
        alive: true,
        aiState: 'roam',
        targetPos: new THREE.Vector3(bx, by, bz),
        fireCooldown: 0.8 + Math.random() * 1.2,
        strafeDir: Math.random() > 0.5 ? 1 : -1,
        strafeTimer: 1.5 + Math.random() * 2,
        lastFiredTime: -10,
        taggedUntil: 0,
        animPhase: Math.random() * 6,
        muzzleFlashTimer: 0,
      });
    }
  }

  private showAnnouncement(text: string, duration = 2.4): void {
    this.announcement = text;
    this.announcementTimer = duration;
  }

  private addKillFeed(
    killer: string,
    victim: string,
    weapon: string,
    headshot: boolean,
    isPlayerKiller: boolean,
    isPlayerVictim: boolean
  ): void {
    this.killFeed.unshift({
      id: this.killFeedCounter++,
      killer,
      victim,
      weapon,
      headshot,
      isPlayerKiller,
      isPlayerVictim,
      timestamp: performance.now(),
    });
    if (this.killFeed.length > 4) {
      this.killFeed.pop();
    }
  }

  private updateZoneVisuals(): void {
    this.world.safeZoneWall.position.set(this.zoneCurrent.x, 44, this.zoneCurrent.z);
    this.world.safeZoneWall.scale.set(
      Math.max(1.5, this.zoneCurrent.radius),
      1,
      Math.max(1.5, this.zoneCurrent.radius)
    );
    this.world.nextZoneRing.visible = this.phase === 'playing' || this.phase === 'parachute';
    this.world.nextZoneRing.position.set(
      this.zoneNext.x,
      groundHeightAt(this.zoneNext.x, this.zoneNext.z) + 0.25,
      this.zoneNext.z
    );
    this.world.nextZoneRing.scale.set(
      Math.max(1.5, this.zoneNext.radius),
      Math.max(1.5, this.zoneNext.radius),
      1
    );
  }

  // === INPUT HANDLERS ===
  private handleResize(): void {
    if (this.disposed) return;
    const w = this.container.clientWidth || window.innerWidth;
    const h = this.container.clientHeight || window.innerHeight;
    this.camera.aspect = w / h;
    this.camera.updateProjectionMatrix();
    this.renderer.setSize(w, h);
  }

  private handlePointerLockChange(): void {
    this.pointerLocked = document.pointerLockElement === this.renderer.domElement;
    if (!this.pointerLocked) {
      this.mouseDownLeft = false;
      this.mouseDownRight = false;
    }
    this.emitHud();
  }

  private handleKeyDown(e: KeyboardEvent): void {
    if (e.repeat && (e.code === 'KeyG' || e.code === 'KeyR' || e.code === 'KeyE' || e.code === 'KeyH')) return;
    this.keys.add(e.code);

    if (e.code === 'Escape') {
      if (this.phase === 'playing' || this.phase === 'parachute' || this.phase === 'paused') {
        this.togglePause();
      }
      return;
    }

    if (this.phase === 'parachute') {
      if (e.code === 'Space') {
        this.deployParachuteEarly();
      }
      return;
    }

    if (this.phase !== 'playing') return;

    switch (e.code) {
      case 'Digit1':
        this.switchSlot(0);
        break;
      case 'Digit2':
        this.switchSlot(1);
        break;
      case 'Digit3':
        this.switchSlot(2);
        break;
      case 'KeyR':
        this.triggerReload();
        break;
      case 'KeyG':
        this.deployGlooWall();
        break;
      case 'KeyH':
      case 'Digit4':
        this.startMedkit();
        break;
      case 'KeyC':
        this.crouchToggle = !this.crouchToggle;
        break;
      case 'KeyE':
      case 'KeyF':
        this.interactNearbyLoot();
        break;
      case 'KeyV':
        this.toggleAds();
        break;
    }
  }

  private handleKeyUp(e: KeyboardEvent): void {
    this.keys.delete(e.code);
  }

  private handleMouseDown(e: MouseEvent): void {
    if (this.phase !== 'playing' && this.phase !== 'parachute') return;
    soundEngine.unlock();

    if (!this.pointerLocked && this.phase === 'playing') {
      this.requestPointerLockSafe();
    }

    if (e.button === 0) {
      this.mouseDownLeft = true;
      this.fireRequestedOnce = true;
      if (!this.pointerLocked) {
        this.isDraggingLook = true;
        this.lastDragX = e.clientX;
        this.lastDragY = e.clientY;
      }
    } else if (e.button === 2) {
      this.mouseDownRight = true;
    }
  }

  private handleMouseUp(e: MouseEvent): void {
    if (e.button === 0) {
      this.mouseDownLeft = false;
      this.isDraggingLook = false;
    } else if (e.button === 2) {
      this.mouseDownRight = false;
    }
  }

  private handleMouseMove(e: MouseEvent): void {
    if (this.phase !== 'playing' && this.phase !== 'parachute') return;
    const isScoped = this.isPlayerScoped();
    const sens = isScoped ? 0.00095 : this.isPlayerAds() ? 0.0017 : 0.0024;

    if (this.pointerLocked) {
      this.pYaw -= e.movementX * sens;
      this.pPitch = THREE.MathUtils.clamp(this.pPitch - e.movementY * sens, -0.82, 0.72);
    } else if (this.isDraggingLook) {
      const dx = e.clientX - this.lastDragX;
      const dy = e.clientY - this.lastDragY;
      this.lastDragX = e.clientX;
      this.lastDragY = e.clientY;
      this.pYaw -= dx * sens * 1.4;
      this.pPitch = THREE.MathUtils.clamp(this.pPitch - dy * sens * 1.4, -0.82, 0.72);
    }
  }

  private handleWheel(e: WheelEvent): void {
    if (this.phase !== 'playing') return;
    const dir = e.deltaY > 0 ? 1 : -1;
    for (let step = 1; step <= 3; step++) {
      const next = (this.activeSlot + dir * step + 3) % 3;
      if (this.slots[next]) {
        this.switchSlot(next);
        break;
      }
    }
  }

  private isPlayerAds(): boolean {
    return this.phase === 'playing' && (this.mouseDownRight || this.adsToggle);
  }

  private isPlayerScoped(): boolean {
    if (!this.isPlayerAds()) return false;
    const slot = this.slots[this.activeSlot];
    return Boolean(slot && WEAPONS[slot.weaponId].hasScopeOverlay);
  }

  // === MAIN LOOP (GPU rAF + Software-WebGL afterDraw fenceSync pacing) ===
  private afterDraw(cb: () => void): void {
    const gl = this.renderer.getContext() as WebGL2RenderingContext;
    const sync = gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE, 0);
    gl.flush();
    const poll = () => {
      if (this.disposed) {
        if (sync) gl.deleteSync(sync);
        return;
      }
      const state = sync && gl.getSyncParameter(sync, gl.SYNC_STATUS);
      if (state === gl.UNSIGNALED) {
        this.frameId = window.setTimeout(poll, 5);
      } else {
        if (sync) gl.deleteSync(sync);
        this.frameId = window.setTimeout(cb, 80);
      }
    };
    this.frameId = window.setTimeout(poll, 5);
  }

  private tick = (): void => {
    if (this.disposed) return;
    const now = performance.now();
    const dt = Math.min(0.05, Math.max(0.001, (now - this.lastTimestamp) / 1000));
    this.lastTimestamp = now;

    this.update(dt, now);
    this.renderer.render(this.scene, this.camera);

    if (this.isSoftwareGl) {
      this.afterDraw(this.tick);
    } else {
      this.frameId = requestAnimationFrame(this.tick);
    }
  };

  private update(dt: number, nowMs: number): void {
    // Subtle ocean shimmer
    this.world.oceanMesh.position.y = -0.35 + Math.sin(nowMs * 0.0012) * 0.06;

    if (this.phase === 'lobby') {
      this.lobbyOrbitAngle += dt * 0.28;
      this.playerRig.root.rotation.y = Math.PI + Math.sin(this.lobbyOrbitAngle * 0.8) * 0.35;
      const breath = Math.sin(nowMs * 0.003) * 0.025;
      this.playerRig.bodyGroup.position.y = breath;

      const camR = 5.4;
      const targetCamX = this.px + Math.sin(this.lobbyOrbitAngle * 0.45) * camR * 0.55;
      const targetCamZ = this.pz + camR;
      const targetCamY = this.py + 2.05;
      this.camera.position.set(targetCamX, targetCamY, targetCamZ);
      this.camera.lookAt(this.px, this.py + 1.25, this.pz);
      return;
    }

    if (this.phase === 'paused' || this.phase === 'victory' || this.phase === 'eliminated') {
      this.updateEffects(dt);
      return;
    }

    this.survivalTime += dt;

    // Timers
    if (this.announcementTimer > 0) {
      this.announcementTimer -= dt;
      if (this.announcementTimer <= 0) this.announcement = null;
    }
    if (this.hitMarkerTimer > 0) {
      this.hitMarkerTimer -= dt;
      if (this.hitMarkerTimer <= 0) this.hitMarker = 'none';
    }
    if (this.damageFlash > 0) {
      this.damageFlash = Math.max(0, this.damageFlash - dt * 2.2);
    }
    if (this.playerMuzzleFlashTimer > 0) {
      this.playerMuzzleFlashTimer -= dt;
      if (this.playerMuzzleFlashTimer <= 0) {
        this.playerRig.muzzleFlash.visible = false;
      }
    }

    // Update Cargo Plane & Airdrop
    this.updateCargoPlane(dt);

    // Update Player
    if (this.phase === 'parachute') {
      this.updateParachute(dt);
    } else if (this.phase === 'playing') {
      this.updatePlayerMovement(dt);
      this.updatePlayerCombat(dt, nowMs);
      this.updatePlayerPassives(dt);
    }

    // Update Safe Zone, Bots, Loot, and Visual Effects
    this.updateSafeZone(dt);
    this.updateBots(dt, nowMs);
    this.updateLoot(dt, nowMs);
    this.updateEffects(dt);
    this.updateThirdPersonCamera(dt);

    // Emit HUD snapshot at ~20Hz for ultra-smooth zero-lag React updates
    this.hudEmitAccum += dt;
    if (this.hudEmitAccum >= 0.05) {
      this.hudEmitAccum = 0;
      this.emitHud();
    }
  }

  private updateCargoPlane(dt: number): void {
    if (!this.planeActive) return;
    this.planeProgress += dt * 0.045;
    const zPos = THREE.MathUtils.lerp(180, -180, this.planeProgress);
    const xPos = this.zoneNext.x * 0.6;
    this.cargoPlane.position.set(xPos, 98, zPos);
    this.cargoPlane.rotation.y = 0;

    if (!this.airdropDropped && this.planeProgress >= 0.48) {
      this.airdropDropped = true;
      const dropX = THREE.MathUtils.clamp(this.zoneNext.x + (Math.random() - 0.5) * 24, -85, 85);
      const dropZ = THREE.MathUtils.clamp(this.zoneNext.z + (Math.random() - 0.5) * 24, -85, 85);
      this.createLootPickup('airdrop', dropX, 78, dropZ, 'awm', 3, true);
      this.showAnnouncement('SUPPLY AIRDROP INCOMING — CHECK RADAR', 3.2);
    }

    if (this.planeProgress >= 1.05) {
      this.planeActive = false;
      this.cargoPlane.visible = false;
    }
  }

  private updateParachute(dt: number): void {
    const groundY = groundHeightAt(this.px, this.pz);
    const altitude = Math.max(0, this.py - groundY);

    if (!this.parachuteOpen && altitude <= 42) {
      this.parachuteOpen = true;
      this.playerRig.parachuteGroup.visible = true;
      soundEngine.playPickup();
      this.showAnnouncement('PARACHUTE DEPLOYED', 1.5);
    }

    // Arrow-key look fallback
    if (this.keys.has('ArrowLeft')) this.pYaw += dt * 1.9;
    if (this.keys.has('ArrowRight')) this.pYaw -= dt * 1.9;

    const moveF = (this.keys.has('KeyW') ? 1 : 0) - (this.keys.has('KeyS') ? 1 : 0);
    const moveR = (this.keys.has('KeyD') ? 1 : 0) - (this.keys.has('KeyA') ? 1 : 0);
    const glideSpeed = this.parachuteOpen ? 18 : 26;
    const fallSpeed = this.parachuteOpen ? 10.5 : 23;

    const sinY = Math.sin(this.pYaw);
    const cosY = Math.cos(this.pYaw);
    const dx = (-sinY * moveF + cosY * moveR) * glideSpeed * dt;
    const dz = (-cosY * moveF - sinY * moveR) * glideSpeed * dt;

    this.px = THREE.MathUtils.clamp(this.px + dx, -108, 108);
    this.pz = THREE.MathUtils.clamp(this.pz + dz, -108, 108);
    this.py -= fallSpeed * dt;

    // Tilt character slightly during skydive/glide
    this.playerRig.root.position.set(this.px, this.py, this.pz);
    this.playerRig.root.rotation.y = this.pYaw;
    this.playerRig.bodyGroup.rotation.x = this.parachuteOpen ? -0.15 : -0.65;

    if (this.py <= groundY + 0.15) {
      this.py = groundY;
      this.onGround = true;
      this.parachuteOpen = false;
      this.playerRig.parachuteGroup.visible = false;
      this.playerRig.bodyGroup.rotation.x = 0;
      this.phase = 'playing';
      this.pPitch = -0.05;
      this.showAnnouncement('TOUCHDOWN — ELIMINATE RIVALS FOR BOOYAH!', 2.6);
      this.emitHud();
    }
  }

  private updatePlayerMovement(dt: number): void {
    // Arrow keys fallback for looking around without pointer lock
    if (this.keys.has('ArrowLeft')) this.pYaw += dt * 2.1;
    if (this.keys.has('ArrowRight')) this.pYaw -= dt * 2.1;
    if (this.keys.has('ArrowUp')) this.pPitch = THREE.MathUtils.clamp(this.pPitch + dt * 1.3, -0.82, 0.72);
    if (this.keys.has('ArrowDown')) this.pPitch = THREE.MathUtils.clamp(this.pPitch - dt * 1.3, -0.82, 0.72);

    const charDef = CHARACTERS[this.selectedChar];
    const moveF = (this.keys.has('KeyW') ? 1 : 0) - (this.keys.has('KeyS') ? 1 : 0);
    const moveR = (this.keys.has('KeyD') ? 1 : 0) - (this.keys.has('KeyA') ? 1 : 0);
    const isMoving = moveF !== 0 || moveR !== 0;

    const wantsSprint =
      (this.keys.has('ShiftLeft') || this.keys.has('ShiftRight')) &&
      moveF > 0 &&
      !this.isPlayerAds() &&
      !this.crouchToggle;

    if (wantsSprint && this.healing) {
      this.healing = false;
    }

    let speed = 8.4 * charDef.speedMult;
    if (wantsSprint) speed *= 1.38;
    else if (this.crouchToggle) speed *= 0.56;
    else if (this.isPlayerAds() || this.healing) speed *= 0.58;

    const sinY = Math.sin(this.pYaw);
    const cosY = Math.cos(this.pYaw);

    let dirX = -sinY * moveF + cosY * moveR;
    let dirZ = -cosY * moveF - sinY * moveR;
    const len = Math.hypot(dirX, dirZ);
    if (len > 0.001) {
      dirX /= len;
      dirZ /= len;
    }

    const dampFactor = 1 - Math.exp(-14 * dt);
    this.pvx = THREE.MathUtils.lerp(this.pvx, dirX * speed, dampFactor);
    this.pvz = THREE.MathUtils.lerp(this.pvz, dirZ * speed, dampFactor);

    // Jump
    if (this.keys.has('Space') && this.onGround) {
      this.pvy = 7.4;
      this.onGround = false;
      this.crouchToggle = false;
    }

    this.pvy -= 21 * dt;
    const nextX = this.px + this.pvx * dt;
    const nextZ = this.pz + this.pvz * dt;
    const resolved = this.resolveCollisions(nextX, nextZ, this.py, 0.48);

    this.px = resolved.x;
    this.pz = resolved.z;
    this.py += this.pvy * dt;

    const groundY = Math.max(-0.2, groundHeightAt(this.px, this.pz));
    if (this.py <= groundY) {
      this.py = groundY;
      this.pvy = 0;
      this.onGround = true;
    }

    // Clamp to playable island ocean coast
    const distFromCenter = Math.hypot(this.px, this.pz);
    if (distFromCenter > ISLAND_RADIUS - 4) {
      const s = (ISLAND_RADIUS - 4) / distFromCenter;
      this.px *= s;
      this.pz *= s;
    }

    // Animate Player Rig
    this.playerRig.root.position.set(this.px, this.py, this.pz);
    this.playerRig.root.rotation.y = this.pYaw;

    const crouchY = this.crouchToggle ? -0.34 : 0;
    this.playerRig.bodyGroup.position.y = THREE.MathUtils.damp(
      this.playerRig.bodyGroup.position.y,
      crouchY,
      14,
      dt
    );

    if (isMoving && this.onGround) {
      this.playerAnimPhase += dt * (wantsSprint ? 13 : 9);
      const swing = Math.sin(this.playerAnimPhase) * (wantsSprint ? 0.65 : 0.42);
      this.playerRig.leftLeg.rotation.x = swing;
      this.playerRig.rightLeg.rotation.x = -swing;
    } else {
      this.playerRig.leftLeg.rotation.x = THREE.MathUtils.damp(this.playerRig.leftLeg.rotation.x, 0, 12, dt);
      this.playerRig.rightLeg.rotation.x = THREE.MathUtils.damp(this.playerRig.rightLeg.rotation.x, 0, 12, dt);
    }

    // Aim pitch on upper arms & head
    this.playerRig.rightArm.rotation.x = this.pPitch * 0.65;
    this.playerRig.headGroup.rotation.x = this.pPitch * 0.45;
  }

  private resolveCollisions(
    x: number,
    z: number,
    y: number,
    radius: number
  ): { x: number; z: number } {
    let rx = x;
    let rz = z;

    for (const c of this.world.colliders) {
      if (y > c.maxY - 0.1 || y + 1.7 < c.minY) continue;
      const closestX = THREE.MathUtils.clamp(rx, c.minX, c.maxX);
      const closestZ = THREE.MathUtils.clamp(rz, c.minZ, c.maxZ);
      const dx = rx - closestX;
      const dz = rz - closestZ;
      const distSq = dx * dx + dz * dz;
      if (distSq < radius * radius) {
        const dist = Math.sqrt(distSq);
        if (dist > 0.0001) {
          const push = radius - dist;
          rx += (dx / dist) * push;
          rz += (dz / dist) * push;
        } else {
          // Inside box fallback: push out smallest axis
          const penL = Math.abs(rx - c.minX);
          const penR = Math.abs(c.maxX - rx);
          const penN = Math.abs(rz - c.minZ);
          const penS = Math.abs(c.maxZ - rz);
          const minP = Math.min(penL, penR, penN, penS);
          if (minP === penL) rx = c.minX - radius;
          else if (minP === penR) rx = c.maxX + radius;
          else if (minP === penN) rz = c.minZ - radius;
          else rz = c.maxZ + radius;
        }
      }
    }

    // Collide against deployed Gloo Walls
    for (const g of this.glooEntities) {
      const dx = rx - g.x;
      const dz = rz - g.z;
      const dist = Math.hypot(dx, dz);
      if (dist < 1.35 + radius && dist > 0.001) {
        const push = 1.35 + radius - dist;
        rx += (dx / dist) * push;
        rz += (dz / dist) * push;
      }
    }

    return { x: rx, z: rz };
  }

  private updatePlayerCombat(dt: number, nowMs: number): void {
    if (this.fireCooldown > 0) this.fireCooldown -= dt;
    this.recoilKick = THREE.MathUtils.damp(this.recoilKick, 0, 14, dt);

    // Reload progress
    if (this.reloading) {
      this.reloadTimer += dt;
      if (this.reloadTimer >= this.reloadDuration) {
        const slot = this.slots[this.activeSlot];
        if (slot) {
          const def = WEAPONS[slot.weaponId];
          const needed = def.magSize - slot.ammoInMag;
          const transfer = Math.min(needed, slot.reserveAmmo);
          slot.ammoInMag += transfer;
          slot.reserveAmmo -= transfer;
        }
        this.reloading = false;
        this.emitHud();
      }
    }

    // Healing channel
    if (this.healing) {
      this.healTimer += dt;
      if (this.healTimer >= this.healDuration) {
        this.healing = false;
        this.medkits = Math.max(0, this.medkits - 1);
        this.hp = Math.min(this.maxHp, this.hp + 80);
        soundEngine.playHealComplete();
        this.showAnnouncement('MEDKIT APPLIED +80 HP', 1.4);
        this.emitHud();
      }
    }

    const slot = this.slots[this.activeSlot];
    if (!slot) return;
    const weapon = WEAPONS[slot.weaponId];

    const wantsFire = weapon.automatic
      ? this.mouseDownLeft || this.fireRequestedOnce
      : this.fireRequestedOnce;

    if (wantsFire && this.fireCooldown <= 0 && !this.reloading) {
      this.fireRequestedOnce = false;
      if (slot.ammoInMag <= 0) {
        this.triggerReload();
        return;
      }
      this.firePlayerWeapon(slot, nowMs);
    } else if (!this.mouseDownLeft) {
      this.fireRequestedOnce = false;
    }
  }

  private firePlayerWeapon(slot: WeaponSlotState, nowMs: number): void {
    const weapon = WEAPONS[slot.weaponId];
    const charDef = CHARACTERS[this.selectedChar];
    this.healing = false;

    slot.ammoInMag--;
    this.fireCooldown = 1 / weapon.fireRate;
    this.recoilKick = Math.min(0.14, this.recoilKick + weapon.recoilPitch * 2.2);
    this.pPitch = THREE.MathUtils.clamp(this.pPitch + weapon.recoilPitch * 0.45, -0.82, 0.72);

    // Muzzle flash
    this.playerRig.muzzleFlash.visible = true;
    this.playerRig.muzzleFlash.rotation.z = Math.random() * Math.PI * 2;
    this.playerMuzzleFlashTimer = 0.05;

    soundEngine.playGunshot(weapon.id, 1.0);

    // Compute world muzzle start position
    this.playerRig.root.updateMatrixWorld(true);
    const muzzleWorld = new THREE.Vector3();
    this.playerRig.muzzlePoint.getWorldPosition(muzzleWorld);

    // Build raycast target list: bots hitboxes + gloo walls + barrels + world geometry
    const botHitMeshes: THREE.Object3D[] = [];
    for (const bot of this.bots) {
      if (!bot.alive) continue;
      botHitMeshes.push(bot.rig.headHitbox, bot.rig.bodyHitbox);
    }
    const glooMeshes = this.glooEntities.map((g) => g.hitMesh);
    const allTargets: THREE.Object3D[] = [
      ...botHitMeshes,
      ...glooMeshes,
      ...this.world.bulletMeshes,
    ];

    const isAds = this.isPlayerAds();
    const baseSpread = isAds ? weapon.adsSpread : weapon.spread;

    for (let p = 0; p < weapon.pellets; p++) {
      const sx = (Math.random() - 0.5) * baseSpread * 2;
      const sy = (Math.random() - 0.5) * baseSpread * 2;
      _ndcCenter.set(sx, sy);
      _raycaster.setFromCamera(_ndcCenter, this.camera);
      _raycaster.far = weapon.range;

      const hits = _raycaster.intersectObjects(allTargets, false);
      let endPoint = _raycaster.ray.origin
        .clone()
        .add(_raycaster.ray.direction.clone().multiplyScalar(weapon.range));

      if (hits.length > 0) {
        const hit = hits[0];
        endPoint.copy(hit.point);
        const ud = hit.object.userData;

        if (ud?.entityId && ud?.isBot) {
          const bot = this.bots.find((b) => b.id === ud.entityId);
          if (bot && bot.alive) {
            const isHead = ud.hitbox === 'head';
            let rawDmg = weapon.damage;
            if (isHead) {
              rawDmg *= weapon.headshotMult * charDef.headshotBonus;
              const helmetReduce = bot.helmetLevel === 3 ? 0.35 : bot.helmetLevel === 2 ? 0.25 : bot.helmetLevel === 1 ? 0.14 : 0;
              rawDmg *= 1 - helmetReduce / charDef.armorPen;
            } else {
              const vestReduce = bot.vestLevel === 3 ? 0.42 : bot.vestLevel === 2 ? 0.28 : bot.vestLevel === 1 ? 0.16 : 0;
              rawDmg *= 1 - vestReduce / charDef.armorPen;
            }

            const finalDmg = Math.max(8, Math.round(rawDmg));
            this.applyDamageToBot(bot, finalDmg, isHead, weapon.name, 'YOU', true, hit.point, nowMs);
          }
        } else if (ud?.glooId) {
          this.damageGlooWall(ud.glooId, weapon.damage * 1.15, hit.point);
        } else if (ud?.barrelId) {
          this.damageBarrel(ud.barrelId, weapon.damage, 'YOU', true);
        } else {
          this.spawnImpactParticles(hit.point, 0xd6d3d1, 3);
        }
      }

      this.spawnTracer(muzzleWorld, endPoint, weapon.id === 'awm' ? 0xfef08a : 0xffedd5);
    }

    if (slot.ammoInMag === 0 && slot.reserveAmmo > 0) {
      this.triggerReload();
    }
  }

  private applyDamageToBot(
    bot: BotEntity,
    dmg: number,
    headshot: boolean,
    weaponName: string,
    attackerName: string,
    attackerIsPlayer: boolean,
    hitPoint: THREE.Vector3,
    nowMs: number
  ): void {
    if (!bot.alive) return;
    bot.hp -= dmg;

    if (attackerIsPlayer) {
      this.damageDealt += dmg;
      if (this.selectedChar === 'moco') {
        bot.taggedUntil = nowMs + 8500;
      }
      soundEngine.playHit(headshot);
      this.hitMarker = headshot ? 'head' : 'body';
      this.hitMarkerTimer = 0.24;

      // Project 3D hit point to screen coordinates for floating Free Fire damage numbers
      _v1.copy(hitPoint).project(this.camera);
      if (_v1.z < 1) {
        const sx = ((_v1.x + 1) / 2) * window.innerWidth;
        const sy = ((-_v1.y + 1) / 2) * window.innerHeight;
        this.callbacks.onDamageNumber({
          id: this.damageNumCounter++,
          amount: dmg,
          headshot,
          screenX: sx + (Math.random() - 0.5) * 18,
          screenY: sy - 10,
          createdAt: nowMs,
        });
      }
    }

    this.spawnImpactParticles(hitPoint, headshot ? 0xef4444 : 0xf59e0b, headshot ? 7 : 4);

    // Bot deploys defensive Gloo Wall when low HP!
    if (bot.alive && bot.hp < 95 && bot.hp > 0 && bot.glooWalls > 0) {
      bot.glooWalls--;
      const angleToPlayer = Math.atan2(bot.x - this.px, bot.z - this.pz);
      const gx = bot.x - Math.sin(angleToPlayer) * 3.1;
      const gz = bot.z - Math.cos(angleToPlayer) * 3.1;
      this.spawnGlooWallAt(gx, groundHeightAt(gx, gz), gz, angleToPlayer);
    }

    if (bot.hp <= 0) {
      bot.alive = false;
      this.dynamicGroup.remove(bot.rig.root);
      this.spawnImpactParticles(new THREE.Vector3(bot.x, bot.y + 1, bot.z), 0xf97316, 10);

      // Drop loot death box
      const dropKind = Math.random() < 0.45 ? 'weapon' : Math.random() < 0.72 ? 'gloo' : 'medkit';
      this.createLootPickup(dropKind, bot.x, groundHeightAt(bot.x, bot.z), bot.z, bot.weaponId);

      this.addKillFeed(attackerName, bot.name, weaponName, headshot, attackerIsPlayer, false);

      if (attackerIsPlayer) {
        this.kills++;
        if (headshot) this.headshots++;
        this.hitMarker = 'kill';
        this.hitMarkerTimer = 0.4;
        soundEngine.playElimination();
        this.showAnnouncement(
          headshot ? `HEADSHOT ELIMINATION — ${bot.name}` : `ELIMINATED ${bot.name}`,
          2.1
        );
      }

      this.checkWinCondition();
    }
  }

  private damageGlooWall(glooId: string, dmg: number, hitPoint: THREE.Vector3): void {
    const idx = this.glooEntities.findIndex((g) => g.id === glooId);
    if (idx === -1) return;
    const g = this.glooEntities[idx];
    g.hp -= dmg;
    this.spawnImpactParticles(hitPoint, 0x7dd3fc, 5);

    const mat = g.hitMesh.material as THREE.MeshStandardMaterial;
    mat.opacity = Math.max(0.35, 0.35 + (g.hp / g.maxHp) * 0.55);

    if (g.hp <= 0) {
      this.dynamicGroup.remove(g.group);
      this.glooEntities.splice(idx, 1);
      this.spawnImpactParticles(new THREE.Vector3(g.x, g.y + 1.2, g.z), 0x38bdf8, 12);
    }
  }

  private damageBarrel(barrelId: string, dmg: number, attackerName: string, attackerIsPlayer: boolean): void {
    const barrel = this.world.barrels.find((b) => b.id === barrelId);
    if (!barrel || barrel.exploded) return;
    barrel.hp -= dmg;
    if (barrel.hp > 0) return;

    barrel.exploded = true;
    barrel.mesh.visible = false;
    soundEngine.playExplosion();

    const origin = new THREE.Vector3(barrel.x, barrel.y + 0.8, barrel.z);
    this.spawnImpactParticles(origin, 0xf97316, 18);
    this.spawnImpactParticles(origin, 0xfef08a, 10);

    const blastRadius = 9.5;
    for (const bot of this.bots) {
      if (!bot.alive) continue;
      const dist = Math.hypot(bot.x - barrel.x, bot.z - barrel.z);
      if (dist < blastRadius) {
        const blastDmg = Math.round(160 * (1 - dist / blastRadius));
        this.applyDamageToBot(
          bot,
          blastDmg,
          false,
          'Barrel Blast',
          attackerName,
          attackerIsPlayer,
          new THREE.Vector3(bot.x, bot.y + 1.1, bot.z),
          performance.now()
        );
      }
    }

    const pDist = Math.hypot(this.px - barrel.x, this.pz - barrel.z);
    if (pDist < blastRadius) {
      const blastDmg = Math.round(125 * (1 - pDist / blastRadius));
      this.damagePlayer(blastDmg, barrel.x, barrel.z, 'Barrel Blast', 'Explosive Barrel');
    }
  }

  private damagePlayer(
    rawDmg: number,
    srcX: number,
    srcZ: number,
    weaponName: string,
    attackerName: string,
    bypassArmor = false
  ): void {
    if (this.phase !== 'playing') return;

    let dmg = rawDmg;
    if (!bypassArmor && this.vestLevel > 0 && this.vestDurability > 0) {
      const red = this.vestLevel === 3 ? 0.45 : this.vestLevel === 2 ? 0.32 : 0.18;
      dmg = Math.max(4, Math.round(rawDmg * (1 - red)));
      this.vestDurability = Math.max(0, this.vestDurability - rawDmg * 0.35);
      if (this.vestDurability <= 0) {
        this.vestLevel = 0;
        this.playerRig.setArmorVisual(0, this.helmetLevel);
      }
    }

    this.hp = Math.max(0, this.hp - dmg);
    this.damageFlash = Math.min(1, this.damageFlash + 0.65);

    // Directional hit indicator relative to player facing yaw
    const worldAngle = Math.atan2(srcX - this.px, srcZ - this.pz);
    const rel = worldAngle - this.pYaw + Math.PI;
    this.damageDirectionDeg = THREE.MathUtils.radToDeg(rel);

    if (this.hp <= 0) {
      this.addKillFeed(attackerName, 'YOU', weaponName, false, false, true);

      if (this.mode === 'clash') {
        this.clashLosses++;
        if (this.clashLosses >= 3) {
          this.finishMatch(false);
        } else {
          this.clashRound++;
          this.showAnnouncement(`ROUND LOST (${this.clashWins} - ${this.clashLosses})`, 2.2);
          this.startClashRound();
        }
        return;
      }

      this.finishMatch(false);
    }
  }

  private updatePlayerPassives(dt: number): void {
    const charDef = CHARACTERS[this.selectedChar];
    if (charDef.epRegenPerSec > 0 && this.ep < this.maxEp) {
      this.ep = Math.min(this.maxEp, this.ep + charDef.epRegenPerSec * dt);
    }
    // Authentic Free Fire EP -> HP conversion
    if (this.hp < this.maxHp && this.ep > 0) {
      const convert = Math.min(this.ep, 2.8 * dt, this.maxHp - this.hp);
      this.ep -= convert;
      this.hp += convert;
    }
  }

  private updateSafeZone(dt: number): void {
    if (!this.zoneShrinking) {
      this.zoneTimer -= dt;
      if (this.zoneTimer <= 0) {
        this.zoneShrinking = true;
        this.zoneShrinkElapsed = 0;
        this.zoneShrinkDuration = this.mode === 'clash' ? 16 : 24;
        this.zoneStart = { ...this.zoneCurrent };
        this.showAnnouncement(`SAFE ZONE PHASE ${this.zonePhase} SHRINKING!`, 2.8);

        // Trigger Airdrop flyby on Zone Phase 1 & 2 in Bermuda Classic
        if (this.mode === 'bermuda' && (this.zonePhase === 1 || this.zonePhase === 2) && !this.planeActive) {
          this.planeActive = true;
          this.planeProgress = 0;
          this.airdropDropped = false;
          this.cargoPlane.visible = true;
        }
      }
    } else {
      this.zoneShrinkElapsed += dt;
      const t = Math.min(1, this.zoneShrinkElapsed / this.zoneShrinkDuration);
      this.zoneCurrent.x = THREE.MathUtils.lerp(this.zoneStart.x, this.zoneNext.x, t);
      this.zoneCurrent.z = THREE.MathUtils.lerp(this.zoneStart.z, this.zoneNext.z, t);
      this.zoneCurrent.radius = THREE.MathUtils.lerp(this.zoneStart.radius, this.zoneNext.radius, t);
      this.updateZoneVisuals();

      if (t >= 1) {
        this.zoneShrinking = false;
        this.zonePhase++;
        this.zoneTimer = this.mode === 'clash' ? 12 : Math.max(14, 24 - this.zonePhase * 3);
        const nextRadius = Math.max(6, this.zoneCurrent.radius * 0.52);
        const shift = (this.zoneCurrent.radius - nextRadius) * 0.35;
        const a = Math.random() * Math.PI * 2;
        this.zoneNext = {
          x: this.zoneCurrent.x + Math.cos(a) * shift,
          z: this.zoneCurrent.z + Math.sin(a) * shift,
          radius: nextRadius,
        };
        this.updateZoneVisuals();
      }
    }

    // Apply zone storm damage to anyone outside blue circle
    this.zoneDamageAccum += dt;
    if (this.zoneDamageAccum >= 1.0) {
      this.zoneDamageAccum = 0;
      const stormDmg = 4 + this.zonePhase * 3;
      if (this.phase === 'playing') {
        const pDist = Math.hypot(this.px - this.zoneCurrent.x, this.pz - this.zoneCurrent.z);
        if (pDist > this.zoneCurrent.radius) {
          this.damagePlayer(stormDmg, this.zoneCurrent.x, this.zoneCurrent.z, 'Safe Zone', 'Zone Storm', true);
        }
      }
      for (const bot of this.bots) {
        if (!bot.alive) continue;
        const bDist = Math.hypot(bot.x - this.zoneCurrent.x, bot.z - this.zoneCurrent.z);
        if (bDist > this.zoneCurrent.radius) {
          this.applyDamageToBot(
            bot,
            stormDmg,
            false,
            'Safe Zone',
            'Zone Storm',
            false,
            new THREE.Vector3(bot.x, bot.y + 1, bot.z),
            performance.now()
          );
        }
      }
    }
  }

  private updateBots(dt: number, nowMs: number): void {
    const aliveBots = this.bots.filter((b) => b.alive);

    for (const bot of aliveBots) {
      if (bot.muzzleFlashTimer > 0) {
        bot.muzzleFlashTimer -= dt;
        if (bot.muzzleFlashTimer <= 0) bot.rig.muzzleFlash.visible = false;
      }
      if (bot.fireCooldown > 0) bot.fireCooldown -= dt;

      // Check zone pressure
      const distToZone = Math.hypot(bot.x - this.zoneNext.x, bot.z - this.zoneNext.z);
      const outsideSafe = distToZone > this.zoneNext.radius * 0.88;

      // Find nearest enemy target (player or another bot)
      let targetX = this.px;
      let targetY = this.py + 1.1;
      let targetZ = this.pz;
      let targetDist = this.phase === 'playing' ? Math.hypot(bot.x - this.px, bot.z - this.pz) : 999;
      let targetBot: BotEntity | null = null;

      if (this.mode === 'bermuda') {
        for (const other of aliveBots) {
          if (other.id === bot.id) continue;
          const d = Math.hypot(bot.x - other.x, bot.z - other.z);
          if (d < targetDist && d < 52) {
            targetDist = d;
            targetX = other.x;
            targetY = other.y + 1.1;
            targetZ = other.z;
            targetBot = other;
          }
        }
      }

      const engageRange = this.mode === 'clash' ? 68 : 54;
      let moveX = 0;
      let moveZ = 0;

      if (outsideSafe && targetDist > 22) {
        // Run inside next safe zone
        const ang = Math.atan2(this.zoneNext.x - bot.x, this.zoneNext.z - bot.z);
        moveX = Math.sin(ang);
        moveZ = Math.cos(ang);
        bot.yaw = ang + Math.PI;
      } else if (targetDist < engageRange) {
        // Engage target with Free Fire strafing!
        const toTargetX = targetX - bot.x;
        const toTargetZ = targetZ - bot.z;
        bot.yaw = Math.atan2(-toTargetX, -toTargetZ);

        bot.strafeTimer -= dt;
        if (bot.strafeTimer <= 0) {
          bot.strafeDir *= -1;
          bot.strafeTimer = 1.2 + Math.random() * 1.8;
        }

        const nx = toTargetX / Math.max(0.01, targetDist);
        const nz = toTargetZ / Math.max(0.01, targetDist);
        // Strafe + adjust ideal range
        const desiredDist = bot.weaponId === 'm1887' || bot.weaponId === 'mp40' ? 12 : 24;
        const pushFactor = targetDist > desiredDist + 4 ? 0.55 : targetDist < desiredDist - 4 ? -0.45 : 0;
        moveX = nx * pushFactor - nz * bot.strafeDir * 0.72;
        moveZ = nz * pushFactor + nx * bot.strafeDir * 0.72;

        // Fire if cooldown ready and line of sight clear
        if (bot.fireCooldown <= 0 && targetDist < engageRange) {
          this.botAttemptFire(bot, targetX, targetY, targetZ, targetDist, targetBot, nowMs);
        }
      } else {
        // Roam toward landmarks / zone center
        const dGoal = Math.hypot(bot.targetPos.x - bot.x, bot.targetPos.z - bot.z);
        if (dGoal < 5) {
          const a = Math.random() * Math.PI * 2;
          const r = Math.random() * Math.min(72, this.zoneNext.radius * 0.85);
          bot.targetPos.set(
            this.zoneNext.x + Math.cos(a) * r,
            0,
            this.zoneNext.z + Math.sin(a) * r
          );
        }
        const ang = Math.atan2(bot.targetPos.x - bot.x, bot.targetPos.z - bot.z);
        moveX = Math.sin(ang);
        moveZ = Math.cos(ang);
        bot.yaw = ang + Math.PI;
      }

      const mLen = Math.hypot(moveX, moveZ);
      const botSpeed = outsideSafe ? 7.2 : 5.6;
      if (mLen > 0.01) {
        const nx = bot.x + (moveX / mLen) * botSpeed * dt;
        const nz = bot.z + (moveZ / mLen) * botSpeed * dt;
        const resolved = this.resolveCollisions(nx, nz, bot.y, 0.48);
        bot.x = resolved.x;
        bot.z = resolved.z;
        bot.animPhase += dt * 9;
        const swing = Math.sin(bot.animPhase) * 0.45;
        bot.rig.leftLeg.rotation.x = swing;
        bot.rig.rightLeg.rotation.x = -swing;
      }

      bot.y = Math.max(-0.2, groundHeightAt(bot.x, bot.z));
      bot.rig.root.position.set(bot.x, bot.y, bot.z);
      bot.rig.root.rotation.y = bot.yaw;
    }
  }

  private botAttemptFire(
    bot: BotEntity,
    tx: number,
    ty: number,
    tz: number,
    dist: number,
    targetBot: BotEntity | null,
    nowMs: number
  ): void {
    const w = WEAPONS[bot.weaponId];
    bot.fireCooldown = Math.max(0.28, (1 / w.fireRate) * 2.1 + Math.random() * 0.35);

    _v1.set(bot.x, bot.y + 1.45, bot.z);
    _v2.set(tx, ty, tz).sub(_v1).normalize();
    _raycaster.set(_v1, _v2);
    _raycaster.far = dist - 0.5;

    // Check if blocked by terrain/buildings or Gloo Wall
    const blockers: THREE.Object3D[] = [
      ...this.glooEntities.map((g) => g.hitMesh),
      ...this.world.bulletMeshes,
    ];
    const blockHits = _raycaster.intersectObjects(blockers, false);

    bot.lastFiredTime = nowMs;
    bot.rig.muzzleFlash.visible = true;
    bot.muzzleFlashTimer = 0.06;

    const pDist = Math.hypot(bot.x - this.px, bot.z - this.pz);
    if (pDist < 75) {
      soundEngine.playGunshot(bot.weaponId, Math.max(0.08, 1 - pDist / 75) * 0.55);
    }

    if (blockHits.length > 0) {
      const hit = blockHits[0];
      this.spawnTracer(_v1.clone(), hit.point, 0xfca5a5);
      if (hit.object.userData?.glooId) {
        this.damageGlooWall(hit.object.userData.glooId, w.damage * 0.9, hit.point);
      }
      return;
    }

    // Visual tracer with slight bot inaccuracy
    const hitChance = Math.max(0.18, 0.52 - dist * 0.006);
    const hit = Math.random() < hitChance;
    const endPoint = new THREE.Vector3(
      tx + (hit ? 0 : (Math.random() - 0.5) * 2.2),
      ty + (hit ? 0 : (Math.random() - 0.5) * 1.4),
      tz + (hit ? 0 : (Math.random() - 0.5) * 2.2)
    );
    this.spawnTracer(_v1.clone(), endPoint, 0xfca5a5);

    if (!hit) return;

    const botDmg = Math.round(w.damage * 0.48);
    if (targetBot) {
      this.applyDamageToBot(
        targetBot,
        botDmg * 1.35,
        Math.random() < 0.18,
        w.name,
        bot.name,
        false,
        endPoint,
        nowMs
      );
    } else if (this.phase === 'playing') {
      this.damagePlayer(botDmg, bot.x, bot.z, w.name, bot.name);
    }
  }

  private updateLoot(dt: number, nowMs: number): void {
    let closestPrompt: NearbyLootPrompt | null = null;
    let closestRef: LootItem | null = null;
    let closestDist = 3.2;

    for (const item of this.lootItems) {
      if (item.collected) continue;

      if (item.descending) {
        const gY = groundHeightAt(item.x, item.z);
        item.y -= 9.5 * dt;
        if (item.y <= gY) {
          item.y = gY;
          item.descending = false;
        }
        item.mesh.position.y = item.y;
      } else if (!item.isAirdrop) {
        item.mesh.rotation.y += dt * 1.6;
        item.mesh.position.y = item.y + Math.sin(nowMs * 0.004 + item.x) * 0.08;
      }

      if (this.phase !== 'playing') continue;
      const dist = Math.hypot(item.x - this.px, item.z - this.pz);

      // Auto-loot consumables & armor upgrades
      if (dist < 2.2 && !item.descending) {
        if (item.kind === 'medkit' && this.medkits < 6) {
          this.medkits++;
          this.collectLootEntity(item);
          soundEngine.playPickup();
          continue;
        }
        if (item.kind === 'gloo' && this.glooWalls < 8) {
          this.glooWalls = Math.min(8, this.glooWalls + 2);
          this.collectLootEntity(item);
          soundEngine.playPickup();
          continue;
        }
        if (item.kind === 'vest' && (item.level ?? 1) > this.vestLevel) {
          this.vestLevel = item.level ?? 2;
          this.vestDurability = this.vestLevel * 70;
          this.playerRig.setArmorVisual(this.vestLevel, this.helmetLevel);
          this.collectLootEntity(item);
          soundEngine.playPickup();
          this.showAnnouncement(`EQUIPPED LV.${this.vestLevel} TACTICAL VEST`, 1.4);
          continue;
        }
        if (item.kind === 'helmet' && (item.level ?? 1) > this.helmetLevel) {
          this.helmetLevel = item.level ?? 2;
          this.playerRig.setArmorVisual(this.vestLevel, this.helmetLevel);
          this.collectLootEntity(item);
          soundEngine.playPickup();
          this.showAnnouncement(`EQUIPPED LV.${this.helmetLevel} HELMET`, 1.4);
          continue;
        }
      }

      // Prompt for weapons & Airdrop
      if ((item.kind === 'weapon' || item.kind === 'airdrop') && !item.descending && dist < closestDist) {
        closestDist = dist;
        closestRef = item;
        closestPrompt = {
          id: item.id,
          label: item.label,
          sublabel: item.sublabel,
          kind: item.kind,
        };
      }
    }

    this.nearbyLoot = closestPrompt;
    this.nearbyLootRef = closestRef;
  }

  private collectLootEntity(item: LootItem): void {
    item.collected = true;
    this.dynamicGroup.remove(item.mesh);
  }

  private spawnTracer(start: THREE.Vector3, end: THREE.Vector3, colorHex: number): void {
    const dist = start.distanceTo(end);
    if (dist < 0.2) return;
    const mat = new THREE.MeshBasicMaterial({
      color: colorHex,
      transparent: true,
      opacity: 0.85,
    });
    const mesh = new THREE.Mesh(this.tracerGeo, mat);
    mesh.position.copy(start).lerp(end, 0.5);
    mesh.scale.set(1, dist, 1);
    mesh.lookAt(end);
    mesh.rotateX(Math.PI / 2);
    this.dynamicGroup.add(mesh);
    this.tracers.push({ mesh, life: 0.085, maxLife: 0.085 });
  }

  private spawnImpactParticles(pos: THREE.Vector3, colorHex: number, count: number): void {
    const mat = new THREE.MeshBasicMaterial({ color: colorHex, transparent: true, opacity: 0.95 });
    for (let i = 0; i < count; i++) {
      const m = new THREE.Mesh(this.particleGeo, mat);
      m.position.copy(pos);
      m.scale.setScalar(0.6 + Math.random() * 0.9);
      this.dynamicGroup.add(m);
      this.particles.push({
        mesh: m,
        vel: new THREE.Vector3(
          (Math.random() - 0.5) * 9,
          2 + Math.random() * 6,
          (Math.random() - 0.5) * 9
        ),
        life: 0.35 + Math.random() * 0.25,
        maxLife: 0.6,
        gravity: 16,
      });
    }
  }

  private updateEffects(dt: number): void {
    for (let i = this.tracers.length - 1; i >= 0; i--) {
      const t = this.tracers[i];
      t.life -= dt;
      if (t.life <= 0) {
        this.dynamicGroup.remove(t.mesh);
        (t.mesh.material as THREE.Material).dispose();
        this.tracers.splice(i, 1);
      } else {
        (t.mesh.material as THREE.MeshBasicMaterial).opacity = t.life / t.maxLife;
      }
    }

    for (let i = this.particles.length - 1; i >= 0; i--) {
      const p = this.particles[i];
      p.life -= dt;
      if (p.life <= 0) {
        this.dynamicGroup.remove(p.mesh);
        this.particles.splice(i, 1);
      } else {
        p.vel.y -= p.gravity * dt;
        p.mesh.position.addScaledVector(p.vel, dt);
        p.mesh.rotation.x += dt * 7;
        p.mesh.rotation.y += dt * 5;
        p.mesh.scale.setScalar(Math.max(0.05, p.life / p.maxLife));
      }
    }
  }

  private updateThirdPersonCamera(dt: number): void {
    const isAds = this.isPlayerAds();
    const isScoped = this.isPlayerScoped();
    const slot = this.slots[this.activeSlot];
    const weapon = slot ? WEAPONS[slot.weaponId] : WEAPONS.m4a1;

    // Hide own player mesh during sniper scope zoom for clean 4x lens view
    this.playerRig.root.visible = !isScoped;

    const isSprinting =
      (this.keys.has('ShiftLeft') || this.keys.has('ShiftRight')) &&
      this.keys.has('KeyW') &&
      !isAds &&
      this.phase === 'playing';

    const targetFov = isScoped
      ? weapon.zoomFov
      : isAds
        ? weapon.zoomFov
        : isSprinting
          ? 70
          : this.phase === 'parachute'
            ? 74
            : 64;

    this.currentFov = THREE.MathUtils.damp(this.currentFov, targetFov, 12, dt);
    if (Math.abs(this.camera.fov - this.currentFov) > 0.05) {
      this.camera.fov = this.currentFov;
      this.camera.updateProjectionMatrix();
    }

    const eyeH = this.crouchToggle ? 1.28 : 1.62;
    const pivotY = this.py + eyeH;

    const sinY = Math.sin(this.pYaw);
    const cosY = Math.cos(this.pYaw);
    const pitchEff = this.pPitch + this.recoilKick * 0.4;
    const cosP = Math.cos(pitchEff);
    const sinP = Math.sin(pitchEff);

    // Forward look direction
    _v1.set(-sinY * cosP, sinP, -cosY * cosP).normalize();
    // Right shoulder vector
    _v2.set(cosY, 0, -sinY);

    if (isScoped) {
      // First-person scope origin at head
      this.camera.position.set(this.px, pivotY + 0.08, this.pz);
      _v3.copy(this.camera.position).addScaledVector(_v1, 40);
      this.camera.lookAt(_v3);
      return;
    }

    const distBack = this.phase === 'parachute' ? 7.8 : isAds ? 2.4 : 4.6;
    const shoulderOffset = this.phase === 'parachute' ? 0 : isAds ? 0.65 : 0.85;

    const desiredPos = new THREE.Vector3(
      this.px + _v2.x * shoulderOffset - _v1.x * distBack,
      pivotY + (this.phase === 'parachute' ? 2.2 : 0.45) - _v1.y * distBack,
      this.pz + _v2.z * shoulderOffset - _v1.z * distBack
    );

    // Keep camera above terrain
    const camGround = groundHeightAt(desiredPos.x, desiredPos.z) + 0.55;
    if (desiredPos.y < camGround) desiredPos.y = camGround;

    const smoothK = 16;
    this.camPos.x = THREE.MathUtils.damp(this.camPos.x, desiredPos.x, smoothK, dt);
    this.camPos.y = THREE.MathUtils.damp(this.camPos.y, desiredPos.y, smoothK, dt);
    this.camPos.z = THREE.MathUtils.damp(this.camPos.z, desiredPos.z, smoothK, dt);

    const lookTarget = new THREE.Vector3(
      this.px + _v2.x * (shoulderOffset * 0.55) + _v1.x * 32,
      pivotY + _v1.y * 32,
      this.pz + _v2.z * (shoulderOffset * 0.55) + _v1.z * 32
    );
    this.camLook.lerp(lookTarget, 1 - Math.exp(-22 * dt));

    this.camera.position.copy(this.camPos);
    this.camera.lookAt(this.camLook);
  }

  private checkWinCondition(): void {
    const aliveBotsCount = this.bots.filter((b) => b.alive).length;
    if (aliveBotsCount > 0) return;

    if (this.mode === 'clash') {
      this.clashWins++;
      if (this.clashWins >= 3) {
        this.finishMatch(true);
      } else {
        this.clashRound++;
        soundEngine.playBooyah();
        this.showAnnouncement(`ROUND VICTORY (${this.clashWins} - ${this.clashLosses})`, 2.2);
        this.startClashRound();
      }
      return;
    }

    this.finishMatch(true);
  }

  private finishMatch(victory: boolean): void {
    const aliveBotsCount = this.bots.filter((b) => b.alive).length;
    this.placement = victory ? 1 : aliveBotsCount + 1;
    this.phase = victory ? 'victory' : 'eliminated';
    this.playerRig.root.visible = true;
    this.exitPointerLockSafe();
    if (victory) soundEngine.playBooyah();

    this.emitHud();
    this.callbacks.onMatchEnd({
      victory,
      placement: this.placement,
      kills: this.kills,
      headshots: this.headshots,
      damageDealt: this.damageDealt,
      survivalTime: this.survivalTime,
      mode: this.mode,
    });
  }

  private getCurrentLandmarkName(): string {
    let best = 'Bermuda Coast';
    let bestD = Infinity;
    for (const lm of LANDMARKS) {
      const d = Math.hypot(this.px - lm.x, this.pz - lm.z);
      if (d < lm.radius * 1.45 && d < bestD) {
        bestD = d;
        best = lm.name;
      }
    }
    return best;
  }

  private emitHud(): void {
    const now = performance.now();
    const aliveBotsCount = this.bots.filter((b) => b.alive).length;
    const aliveTotal = this.phase === 'eliminated' ? aliveBotsCount : aliveBotsCount + 1;

    // Build radar blips (enemies firing recently, tagged by Moco, or nearby + airdrops)
    const radarBlips: RadarBlip[] = [];
    for (const b of this.bots) {
      if (!b.alive) continue;
      const dist = Math.hypot(b.x - this.px, b.z - this.pz);
      const firingRecently = now - b.lastFiredTime < 3500;
      const tagged = now < b.taggedUntil;
      if (firingRecently || tagged || dist < 30 || this.mode === 'clash') {
        radarBlips.push({
          x: b.x,
          z: b.z,
          type: 'enemy',
          spotted: firingRecently || tagged,
        });
      }
    }
    for (const item of this.lootItems) {
      if (!item.collected && item.isAirdrop) {
        radarBlips.push({ x: item.x, z: item.z, type: 'airdrop' });
      }
    }

    const pZoneDist = Math.hypot(this.px - this.zoneCurrent.x, this.pz - this.zoneCurrent.z);
    const groundY = groundHeightAt(this.px, this.pz);

    this.callbacks.onHudUpdate({
      phase: this.phase,
      mode: this.mode,
      hp: Math.ceil(this.hp),
      maxHp: this.maxHp,
      ep: Math.floor(this.ep),
      maxEp: this.maxEp,
      vestLevel: this.vestLevel,
      vestDurability: Math.round(this.vestDurability),
      helmetLevel: this.helmetLevel,
      aliveCount: aliveTotal,
      totalCombatants: this.totalCombatants,
      kills: this.kills,
      headshots: this.headshots,
      damageDealt: this.damageDealt,
      survivalTime: this.survivalTime,
      placement: this.placement,
      slots: this.slots.map((s) => (s ? { ...s } : null)),
      activeSlot: this.activeSlot,
      reloading: this.reloading,
      reloadProgress: this.reloading ? Math.min(1, this.reloadTimer / this.reloadDuration) : 0,
      glooWalls: this.glooWalls,
      medkits: this.medkits,
      healing: this.healing,
      healProgress: this.healing ? Math.min(1, this.healTimer / this.healDuration) : 0,
      isAds: this.isPlayerAds(),
      isScoped: this.isPlayerScoped(),
      isSprinting: (this.keys.has('ShiftLeft') || this.keys.has('ShiftRight')) && this.keys.has('KeyW'),
      isCrouching: this.crouchToggle,
      altitude: Math.max(0, Math.round(this.py - groundY)),
      parachuteOpen: this.parachuteOpen,
      pointerLocked: this.pointerLocked,
      zonePhase: this.zonePhase,
      zoneTimer: Math.max(0, Math.ceil(this.zoneShrinking ? this.zoneShrinkDuration - this.zoneShrinkElapsed : this.zoneTimer)),
      zoneShrinking: this.zoneShrinking,
      inSafeZone: pZoneDist <= this.zoneCurrent.radius,
      zoneCurrent: { ...this.zoneCurrent },
      zoneNext: { ...this.zoneNext },
      playerPos: { x: this.px, z: this.pz, yaw: this.pYaw },
      radarBlips,
      nearbyLoot: this.nearbyLoot,
      killFeed: [...this.killFeed],
      announcement: this.announcement,
      hitMarker: this.hitMarker,
      damageFlash: this.damageFlash,
      damageDirectionDeg: this.damageDirectionDeg,
      currentLandmark: this.getCurrentLandmarkName(),
      clashRound: this.clashRound,
      clashWins: this.clashWins,
      clashLosses: this.clashLosses,
    });
  }

  public dispose(): void {
    this.disposed = true;
    cancelAnimationFrame(this.frameId);
    clearTimeout(this.frameId);
    window.removeEventListener('resize', this.onResizeBound);
    window.removeEventListener('keydown', this.onKeyDownBound);
    window.removeEventListener('keyup', this.onKeyUpBound);
    window.removeEventListener('mousemove', this.onMouseMoveBound);
    this.renderer.domElement.removeEventListener('mousedown', this.onMouseDownBound);
    window.removeEventListener('mouseup', this.onMouseUpBound);
    this.renderer.domElement.removeEventListener('contextmenu', this.onContextMenuBound);
    document.removeEventListener('pointerlockchange', this.onPointerLockChangeBound);
    window.removeEventListener('wheel', this.onWheelBound);
    this.exitPointerLockSafe();
    this.renderer.dispose();
  }
}
