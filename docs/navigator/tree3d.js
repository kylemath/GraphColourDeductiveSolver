import * as THREE from 'three';
import { OrbitControls } from 'three/addons/controls/OrbitControls.js';

const COLORS = {
  proved: '#3fb950',
  compiled: '#3fb950',
  computed: '#39d2c0',
  inProgress: '#58a6ff',
  exploring: '#bc8cff',
  blocked: '#d29922',
  unstarted: '#7d8590',
  killed: '#f85149'
};
const ORDER = ['proved', 'compiled', 'computed', 'inProgress', 'exploring', 'blocked', 'unstarted', 'killed'];
const REACH = {
  proved: 2.6,
  compiled: 2.6,
  computed: 1.7,
  inProgress: 1.2,
  exploring: 0.82,
  blocked: 0.28,
  unstarted: 0.34,
  killed: 0.1
};

function reachOf(node) {
  const mix = leafMix(node);
  const score = mix.reduce((sum, part) => sum + part.share * (REACH[part.key] ?? 0.4), 0);
  return Math.max(REACH.killed, score);
}

function statusKey(status) {
  return status === 'in-progress' ? 'inProgress' : status;
}

function leafMix(node) {
  if (!window.Tree || node.active === false) return [{ key: statusKey(node.status || 'unstarted'), share: 1 }];
  const active = (node.children || []).filter(child => child.active !== false);
  if (!active.length) return [{ key: statusKey(node.status || 'unstarted'), share: 1 }];
  const stats = Tree.getStats(node);
  if (!stats.leaves) return [{ key: statusKey(node.status || 'unstarted'), share: 1 }];
  return ORDER.filter(key => stats[key]).map(key => ({ key, share: stats[key] / stats.leaves }));
}

function activeChildren(node) {
  return (node.children || []).filter(child =>
    child.active !== false && (!window.Tree || !Tree.isProofConeOnly() || Tree.isInProofCone(child))
  );
}

function opensForward(node) {
  return activeChildren(node).some(child => child.status !== 'killed' && child.status !== 'proved' && child.status !== 'compiled' && child.status !== 'computed');
}

const CLOSED_END = 0.55;

function closedEnd(node) {
  return window.Tree && Tree.isClosedEnd(node);
}

function linkLength(node) {
  const children = activeChildren(node);
  if (closedEnd(node)) return CLOSED_END;
  if (!children.length) return reachOf(node);
  const key = statusKey(node.status);
  if ((key === 'proved' || key === 'compiled' || key === 'computed') && opensForward(node)) return REACH[key];
  return 1;
}

function norm(v) {
  const len = Math.hypot(v.x, v.y, v.z) || 1;
  return { x: v.x / len, y: v.y / len, z: v.z / len };
}

function layout(node, x, y, z, out, spin) {
  const children = activeChildren(node);
  const here = {
    id: node.id,
    title: node.title,
    x,
    y,
    z,
    reach: linkLength(node),
    node
  };
  out.push(here);
  if (!children.length) return here;
  const n = children.length;
  const splay = Math.min(1.15, 0.38 + n * 0.06);
  children.forEach((child, i) => {
    const len = linkLength(child);
    const angle = spin + (n === 1 ? 0.7 : (i / n) * Math.PI * 2);
    const horiz = len * Math.sin(splay);
    const vert = len * Math.cos(splay);
    const childDir = norm({ x: Math.cos(angle) * horiz, y: vert, z: Math.sin(angle) * horiz });
    const placed = layout(
      child,
      x + childDir.x * len,
      y + childDir.y * len,
      z + childDir.z * len,
      out,
      angle + Math.PI / Math.max(n, 2)
    );
    placed.parent = here;
  });
  return here;
}

// Four proof pillars. Slice order on every pie is R, G, B, Y.
const PROOF = [
  {
    id: 'foundation',
    name: 'Foundation',
    color: '#ff4b4b',
    emissive: '#9a2020',
    angle: 0,
    links: ['foundation', 'f5-lean', 'f-jordan-even', 'f-planemap-delete', 'f-planemap-euler-equiv', 'structural-completion-exists', 'structural-f-euler-gate'],
    clues: ['structural-wp7-charging']
  },
  {
    id: 't8-lean-tangle-metatheorem',
    name: 'Meta-theorem',
    color: '#3dde5a',
    emissive: '#146b28',
    angle: Math.PI * 0.5,
    links: ['t8-lean-tangle-metatheorem', 't8-farkas-1cone-sufficient', 't8-farkas-deg14-obstruction', 't8-farkas-2cone-sharp', 't8-deductive-phantom'],
    clues: ['structural-slide-ranks']
  },
  {
    id: 't8-config-to-tangle-genesis',
    name: 'Genesis',
    color: '#4c8dff',
    emissive: '#1c3f8f',
    angle: Math.PI,
    links: ['t8-rsst-seed', 't8-seed-configs', 't8-atomic-91-to-74', 't8-seed-k3-pyramid', 't8-fast-tangle-registry586', 't8-k3-rewrite-system'],
    clues: ['t8-exp2-pured-r18-killed']
  },
  {
    id: 't8-k3-lean-unconditional',
    name: 'Unconditional',
    color: '#ffd84a',
    emissive: '#8a6a10',
    angle: Math.PI * 1.5,
    links: ['t8-k3-lean-unconditional', 't8-immersion-rigidity-586', 't8-kirchhoff-karp-discharging-586', 't8-discharging-pure-walk-lean', 't8-unconditional-four-color', 't8-pure-mathlib-euler-gate', 't8-b5', 't8-b6', 't8-assembly'],
    clues: ['t8-exp3-zero-charge-crystal']
  }
];
const CLUE_WEIGHT = 0.5;
const UP = new THREE.Vector3(0, 1, 0);
const _dir = new THREE.Vector3();
const _mid = new THREE.Vector3();
const _label = new THREE.Vector3();

function layoutFlat(root, out) {
  const ranges = new Map();
  let cursor = 0;
  const rootGap = 6;
  function measure(node, depth) {
    const children = activeChildren(node);
    if (!children.length) {
      const span = { min: cursor, max: cursor };
      cursor += 1;
      ranges.set(node.id, span);
      return span;
    }
    let min = Infinity;
    let max = -Infinity;
    children.forEach((child, i) => {
      if (depth === 0 && i > 0) cursor += rootGap;
      const span = measure(child, depth + 1);
      min = Math.min(min, span.min);
      max = Math.max(max, span.max);
    });
    const span = { min, max };
    ranges.set(node.id, span);
    return span;
  }
  measure(root, 0);
  const slots = Math.max(cursor, 1);
  const arc = Math.PI * 0.92;
  const radiusStep = 1.85;
  function walk(node, depth, parent) {
    const span = ranges.get(node.id);
    const mid = ((span.min + span.max) / 2 + 0.5) / slots;
    const ang = (mid - 0.5) * arc;
    const radius = depth * radiusStep;
    const here = {
      id: node.id,
      title: node.title,
      x: Math.sin(ang) * radius,
      y: Math.cos(ang) * radius,
      z: 0,
      reach: linkLength(node),
      node,
      parent,
      depth
    };
    out.push(here);
    for (const child of activeChildren(node)) walk(child, depth + 1, here);
  }
  walk(root, 0, null);
}

function contributionMap(root) {
  const direct = new Map();
  const add = (id, index, weight) => {
    let row = direct.get(id);
    if (!row) {
      row = [0, 0, 0, 0];
      direct.set(id, row);
    }
    row[index] += weight;
  };
  PROOF.forEach((proof, index) => {
    for (const id of proof.links) add(id, index, 1);
    for (const id of proof.clues) add(id, index, CLUE_WEIGHT);
  });
  const out = new Map();
  function walk(node) {
    const weights = [0, 0, 0, 0];
    const own = direct.get(node.id);
    if (own) {
      for (let i = 0; i < 4; i++) weights[i] += own[i];
    }
    for (const child of activeChildren(node)) {
      const childWeights = walk(child);
      for (let i = 0; i < 4; i++) weights[i] += childWeights[i];
    }
    out.set(node.id, weights);
    return weights;
  }
  if (root) walk(root);
  return out;
}

function shareLabel(weights) {
  if (!weights) return '';
  const total = weights.reduce((sum, weight) => sum + weight, 0);
  if (total <= 0) return '';
  return PROOF.map((proof, index) => (
    weights[index] > 0 ? proof.name + ' ' + Math.round((100 * weights[index]) / total) + '%' : ''
  )).filter(Boolean).join(' · ');
}

function pieGroup(weights, radius) {
  const group = new THREE.Group();
  const parts = [];
  let total = 0;
  weights.forEach((value, index) => {
    if (value > 0) {
      parts.push({ value, proof: PROOF[index] });
      total += value;
    }
  });
  let angle = -Math.PI / 2;
  const gap = parts.length > 1 ? 0.055 : 0;
  for (const part of parts) {
    const theta = (part.value / total) * Math.PI * 2;
    const sweep = Math.max(0.02, theta - (theta > 0.16 ? gap : 0));
    const geom = parts.length === 1
      ? new THREE.CircleGeometry(radius, 32)
      : wedgeGeometry(radius, angle, sweep);
    const mat = new THREE.MeshStandardMaterial({
      color: part.proof.color,
      emissive: part.proof.emissive,
      emissiveIntensity: 0.5,
      roughness: 0.42,
      metalness: 0.04,
      side: THREE.DoubleSide
    });
    const mesh = new THREE.Mesh(geom, mat);
    mesh.userData.pie = true;
    mesh.userData.baseEmissive = new THREE.Color(part.proof.emissive);
    mesh.userData.baseIntensity = 0.5;
    group.add(mesh);
    angle += theta;
  }
  group.userData.contrib = weights.slice();
  return group;
}

function wedgeGeometry(radius, start, sweep) {
  const shape = new THREE.Shape();
  shape.moveTo(0, 0);
  shape.absarc(0, 0, radius, start, start + sweep, false);
  shape.lineTo(0, 0);
  return new THREE.ShapeGeometry(shape, 10);
}

function spatialCanopy(maxY) {
  const canopyY = maxY + 2.2;
  const pillars = new Map();
  for (const proof of PROOF) {
    pillars.set(proof.id, new THREE.Vector3(
      Math.cos(proof.angle) * 2.3,
      canopyY + 0.5,
      Math.sin(proof.angle) * 2.3
    ));
  }
  return { apex: new THREE.Vector3(0, canopyY + 2.1, 0), pillars };
}

function flatCanopy(nodes, maxY) {
  const rowY = maxY + 2.15;
  const items = PROOF.map((proof, index) => {
    const xs = [];
    for (const id of proof.links.concat(proof.clues)) {
      const pos = nodes.get(id);
      if (pos) xs.push(pos.x);
    }
    const want = xs.length ? xs.reduce((sum, x) => sum + x, 0) / xs.length : (index - 1.5) * 4;
    return { id: proof.id, x: want, want };
  }).sort((a, b) => a.want - b.want);
  const minSep = 3.2;
  for (let i = 1; i < items.length; i++) {
    if (items[i].x < items[i - 1].x + minSep) items[i].x = items[i - 1].x + minSep;
  }
  const meanWant = items.reduce((sum, item) => sum + item.want, 0) / items.length;
  const meanX = items.reduce((sum, item) => sum + item.x, 0) / items.length;
  const shift = meanWant - meanX;
  const pillars = new Map();
  for (const item of items) pillars.set(item.id, new THREE.Vector3(item.x + shift, rowY, 0));
  let apexX = 0;
  for (const pos of pillars.values()) apexX += pos.x;
  return { apex: new THREE.Vector3(apexX / pillars.size, rowY + 2.35, 0), pillars };
}

function easeInOut(t) {
  return t < 0.5 ? 2 * t * t : 1 - ((-2 * t + 2) ** 2) / 2;
}

const TreeView = {
  renderer: null,
  scene: null,
  camera: null,
  controls: null,
  host: null,
  pick: [],
  hoverId: null,
  hoverMesh: null,
  frame: 0,
  flat: false,
  byKey: null,
  pies: [],
  edges: [],
  anim: null,
  labelEl: null,
  labelKey: '',

  rod(material, radius, id) {
    const mesh = new THREE.Mesh(
      new THREE.CylinderGeometry(radius * 0.85, radius, 1, 7),
      material
    );
    mesh.userData.id = id;
    mesh.userData.kind = 'rod';
    return mesh;
  },

  placeRod(mesh, start, end, thin) {
    _dir.subVectors(end, start);
    const length = Math.max(_dir.length(), 0.001);
    _dir.multiplyScalar(1 / length);
    mesh.scale.set(thin || 1, length, thin || 1);
    _mid.copy(start).add(end).multiplyScalar(0.5);
    mesh.position.copy(_mid);
    if (_dir.y < -0.9999) mesh.quaternion.set(1, 0, 0, 0);
    else mesh.quaternion.setFromUnitVectors(UP, _dir);
  },

  placeLine(line, start, end) {
    const attr = line.geometry.attributes.position;
    attr.setXYZ(0, start.x, start.y, start.z);
    attr.setXYZ(1, end.x, end.y, end.z);
    attr.needsUpdate = true;
    line.geometry.computeBoundingSphere();
  },

  mount() {
    this.host = document.getElementById('tree3d-host');
    if (!this.host || this.renderer) return;
    this.renderer = new THREE.WebGLRenderer({ antialias: true, alpha: false });
    this.renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    this.renderer.setClearColor(0x0d1117, 1);
    this.host.appendChild(this.renderer.domElement);
    this.scene = new THREE.Scene();
    this.camera = new THREE.PerspectiveCamera(40, 1, 0.05, 4000);
    this.controls = new OrbitControls(this.camera, this.renderer.domElement);
    this.controls.enableDamping = true;
    this.controls.target.set(0, 2, 0);
    this.scene.add(new THREE.AmbientLight(0xffffff, 0.65));
    const sun = new THREE.DirectionalLight(0xffffff, 1.1);
    sun.position.set(4, 8, 6);
    this.scene.add(sun);
    const resize = new ResizeObserver(() => this.resize());
    resize.observe(this.host);
    this.renderer.domElement.addEventListener('pointerdown', (event) => this.onPick(event));
    this.renderer.domElement.addEventListener('pointermove', (event) => this.onHover(event));
    this.renderer.domElement.addEventListener('pointerleave', () => {
      this.hoverMesh = null;
      this.highlight(null);
    });
    if (!this.labelEl) {
      const label = document.createElement('div');
      label.className = 'tree3d-label';
      label.hidden = true;
      this.host.appendChild(label);
      this.labelEl = label;
    }
    const modeBtn = document.getElementById('btn-tree-mode');
    if (modeBtn && !modeBtn.dataset.bound) {
      modeBtn.dataset.bound = '1';
      modeBtn.addEventListener('click', (event) => {
        event.stopPropagation();
        this.setFlat(!this.flat);
      });
    }
    this.resize();
    const loop = () => {
      this.frame = requestAnimationFrame(loop);
      this.stepAnimation();
      if (this.host.offsetParent !== null) {
        this.controls.update();
        this.billboard();
        this.positionLabel();
        this.renderer.render(this.scene, this.camera);
      }
    };
    loop();
  },

  resize() {
    if (!this.renderer || !this.host) return;
    const w = this.host.clientWidth || 320;
    const h = this.host.clientHeight || 360;
    this.renderer.setSize(w, h, false);
    this.camera.aspect = w / Math.max(h, 1);
    this.camera.updateProjectionMatrix();
  },

  pose(flat) {
    const root = State.getTree();
    const placed = [];
    if (flat) layoutFlat(root, placed);
    else layout(root, 0, 0, 0, placed, 0);
    const nodes = new Map();
    let maxY = 0;
    for (const item of placed) {
      nodes.set(item.id, new THREE.Vector3(item.x, item.y, item.z));
      if (item.y > maxY) maxY = item.y;
    }
    return {
      placed,
      nodes,
      canopy: flat ? flatCanopy(nodes, maxY) : spatialCanopy(maxY)
    };
  },

  makeNode(item, weights) {
    const key = statusKey(item.node.status);
    const solved = key === 'compiled' || key === 'proved';
    const working = !solved && window.Tree && Tree.isWorking(item.id);
    const ended = closedEnd(item.node);
    const reach = item.reach || REACH.unstarted;
    const stub = reach <= REACH.killed + 0.02;
    const isCrown = item.id === '4ct' || item.id === 'track8' || item.id === 't8-k3-lean-unconditional' || item.id === 't8-unconditional-four-color';
    const radius = isCrown ? 0.19 : solved ? 0.145 : working ? 0.11 : stub ? 0.042 : 0.068;
    const total = weights ? weights.reduce((sum, weight) => sum + weight, 0) : 0;
    let visual;
    if (total > 0) {
      visual = pieGroup(weights, Math.max(radius * 1.75, 0.1));
      visual.traverse((obj) => {
        if (!obj.isMesh) return;
        obj.userData.id = item.id;
        obj.userData.kind = 'node';
        obj.userData.working = working;
        obj.userData.solved = solved;
        obj.userData.isCrown = isCrown;
        obj.userData.closedEnd = ended;
        this.pick.push(obj);
      });
      this.pies.push(visual);
      visual.userData.contrib = weights.slice();
    } else {
      visual = new THREE.Mesh(
        ended && !solved
          ? new THREE.OctahedronGeometry(0.11, 0)
          : new THREE.SphereGeometry(radius, 18, 14),
        new THREE.MeshStandardMaterial({
          color: solved ? (isCrown ? '#56d364' : '#3fb950') : ended ? '#7ee787' : (COLORS[key] || COLORS.unstarted),
          emissive: solved ? 0x2ea043 : working ? 0xbc8cff : 0x000000,
          emissiveIntensity: isCrown ? 0.7 : solved ? 0.45 : working ? 0.45 : 0,
          roughness: 0.4
        })
      );
      visual.userData.id = item.id;
      visual.userData.kind = 'node';
      visual.userData.working = working;
      visual.userData.solved = solved;
      visual.userData.isCrown = isCrown;
      visual.userData.closedEnd = ended;
      this.pick.push(visual);
    }
    visual.userData.id = item.id;
    visual.userData.slot = 'node';
    visual.position.set(item.x, item.y, item.z);
    this.byKey.set('node:' + item.id, visual);
    return visual;
  },

  addTreeRod(group, item) {
    const key = statusKey(item.node.status);
    const solved = key === 'compiled' || key === 'proved';
    const working = !solved && window.Tree && Tree.isWorking(item.id);
    const reach = item.reach || REACH.unstarted;
    const stub = reach <= REACH.killed + 0.02;
    const girth = stub ? 0.018 : solved ? 0.055 : 0.022 + reach * 0.016;
    const coat = new THREE.MeshStandardMaterial({
      color: COLORS[key] || COLORS.unstarted,
      roughness: 0.48,
      metalness: 0.04,
      emissive: solved ? 0x1f6f32 : working ? 0x3a2458 : 0x000000,
      emissiveIntensity: solved ? 0.4 : working ? 0.3 : 0
    });
    const mesh = this.rod(coat, girth, item.id);
    mesh.userData.working = working;
    mesh.userData.solved = solved;
    mesh.userData.parentId = item.parent.id;
    const fromKey = 'node:' + item.parent.id;
    const toKey = 'node:' + item.id;
    this.placeRod(mesh, this.byKey.get(fromKey).position, this.byKey.get(toKey).position, this.flat ? 0.42 : 1);
    group.add(mesh);
    this.pick.push(mesh);
    this.edges.push({ mesh, fromKey, toKey, kind: 'rod' });
  },

  addLine(group, fromKey, toKey, color, fullOpacity, flatOpacity) {
    const from = this.byKey.get(fromKey);
    const to = this.byKey.get(toKey);
    if (!from || !to) return;
    const geom = new THREE.BufferGeometry();
    geom.setAttribute('position', new THREE.Float32BufferAttribute([0, 0, 0, 0, 0, 0], 3));
    const line = new THREE.Line(geom, new THREE.LineBasicMaterial({
      color,
      transparent: true,
      opacity: this.flat ? flatOpacity : fullOpacity
    }));
    this.placeLine(line, from.position, to.position);
    group.add(line);
    this.edges.push({
      mesh: line,
      fromKey,
      toKey,
      kind: 'line',
      fullOpacity,
      flatOpacity,
      opacityFrom: this.flat ? fullOpacity : flatOpacity
    });
  },

  addCanopy(group, pose, total) {
    const apexTotal = total.reduce((sum, weight) => sum + weight, 0);
    let apex;
    if (apexTotal > 0) {
      apex = pieGroup(total, 0.36);
      apex.traverse((obj) => {
        if (!obj.isMesh) return;
        obj.userData.id = 't8-unconditional-four-color';
        obj.userData.kind = 'node';
        obj.userData.solved = true;
        obj.userData.isCrown = true;
        this.pick.push(obj);
      });
      this.pies.push(apex);
    } else {
      apex = new THREE.Mesh(
        new THREE.SphereGeometry(0.32, 24, 18),
        new THREE.MeshStandardMaterial({
          color: '#56d364',
          emissive: 0x2ea043,
          emissiveIntensity: 0.85,
          roughness: 0.3
        })
      );
      apex.userData.id = 't8-unconditional-four-color';
      apex.userData.kind = 'node';
      apex.userData.solved = true;
      apex.userData.isCrown = true;
      this.pick.push(apex);
    }
    apex.position.copy(pose.canopy.apex);
    apex.userData.slot = 'apex';
    apex.userData.id = 't8-unconditional-four-color';
    apex.userData.contrib = apexTotal > 0 ? total.slice() : null;
    group.add(apex);
    this.byKey.set('apex', apex);

    PROOF.forEach((proof, index) => {
      const pos = pose.canopy.pillars.get(proof.id);
      const mesh = new THREE.Mesh(
        new THREE.SphereGeometry(0.22, 22, 16),
        new THREE.MeshStandardMaterial({
          color: proof.color,
          emissive: proof.emissive,
          emissiveIntensity: 0.72,
          roughness: 0.32
        })
      );
      mesh.position.copy(pos);
      mesh.userData.id = proof.id;
      mesh.userData.kind = 'node';
      mesh.userData.slot = 'pillar';
      mesh.userData.solved = true;
      mesh.userData.isCrown = true;
      mesh.userData.baseEmissive = new THREE.Color(proof.emissive);
      mesh.userData.baseIntensity = 0.72;
      const one = [0, 0, 0, 0];
      one[index] = 1;
      mesh.userData.contrib = one;
      group.add(mesh);
      this.pick.push(mesh);
      this.byKey.set('pillar:' + proof.id, mesh);

      const bridge = this.rod(new THREE.MeshStandardMaterial({
        color: proof.color,
        emissive: proof.emissive,
        emissiveIntensity: 0.5,
        roughness: 0.4
      }), 0.045, proof.id);
      bridge.userData.solved = true;
      bridge.userData.baseEmissive = new THREE.Color(proof.emissive);
      bridge.userData.baseIntensity = 0.5;
      const fromKey = 'pillar:' + proof.id;
      this.placeRod(bridge, mesh.position, apex.position, this.flat ? 0.42 : 1);
      group.add(bridge);
      this.pick.push(bridge);
      this.edges.push({ mesh: bridge, fromKey, toKey: 'apex', kind: 'rod' });

      for (const targetId of proof.links) {
        this.addLine(group, fromKey, 'node:' + targetId, proof.color, 0.55, 0.16);
      }
      for (const clueId of proof.clues) {
        this.addLine(group, fromKey, 'node:' + clueId, proof.color, 0.28, 0.1);
      }
    });
  },

  refresh(options) {
    if (!window.State || !window.Tree) return;
    this.mount();
    const root = State.getTree();
    if (!root || !this.scene) return;
    const from = options && options.from;
    const contrib = contributionMap(root);
    const pose = this.pose(!!this.flat);
    const old = this.scene.getObjectByName('proof-tree');
    if (old) this.scene.remove(old);
    this.pick = [];
    this.pies = [];
    this.edges = [];
    this.byKey = new Map();
    const group = new THREE.Group();
    group.name = 'proof-tree';
    this.group = group;
    for (const item of pose.placed) group.add(this.makeNode(item, contrib.get(item.id)));
    for (const item of pose.placed) {
      if (item.parent) this.addTreeRod(group, item);
    }
    this.addCanopy(group, pose, contrib.get(root.id) || [0, 0, 0, 0]);
    this.scene.add(group);
    const shot = this.flat ? this.frame2d(pose) : this.frame3d(new THREE.Box3().setFromObject(group));
    if (from && from.pos && from.pos.size && from.camera) this.arm(from, shot);
    else {
      this.anim = null;
      this.applyShot(shot);
    }
    this.applyViewControls();
    this.syncModeButton();
    this.syncLegend();
    this.resize();
    this.hoverId = null;
    this.hoverMesh = null;
    this.labelKey = '';
  },

  frame3d(box) {
    const center = box.getCenter(new THREE.Vector3());
    const size = box.getSize(new THREE.Vector3());
    const distance = Math.max(size.x, size.y, size.z, 4) * 1.35;
    return {
      position: new THREE.Vector3(center.x + size.x * 0.08, center.y - size.y * 0.05, distance),
      target: center,
      far: Math.max(400, distance + size.length() + 40)
    };
  },

  frame2d(pose) {
    const box = new THREE.Box3();
    for (const pos of pose.nodes.values()) box.expandByPoint(pos);
    box.expandByPoint(pose.canopy.apex);
    for (const pos of pose.canopy.pillars.values()) box.expandByPoint(pos);
    box.expandByScalar(0.8);
    const size = box.getSize(new THREE.Vector3());
    const center = box.getCenter(new THREE.Vector3());
    const aspect = Math.max(this.camera.aspect || 1, 0.25);
    const fov = this.camera.fov * Math.PI / 180;
    const worldH = Math.max(size.y, size.x / aspect, 4) * 1.12;
    const distance = (worldH * 0.5) / Math.tan(fov / 2);
    return {
      position: new THREE.Vector3(center.x, center.y, center.z + distance),
      target: center,
      far: Math.max(1200, distance * 14)
    };
  },

  applyShot(shot) {
    this.camera.position.copy(shot.position);
    this.controls.target.copy(shot.target);
    this.camera.near = 0.05;
    this.camera.far = shot.far;
    this.camera.updateProjectionMatrix();
    this.controls.update();
  },

  capture() {
    const pos = new Map();
    if (this.byKey) {
      for (const [key, obj] of this.byKey) pos.set(key, obj.position.clone());
    }
    return {
      pos,
      camera: this.camera ? this.camera.position.clone() : null,
      target: this.controls ? this.controls.target.clone() : null,
      far: this.camera ? this.camera.far : 400
    };
  },

  arm(from, shot) {
    const movers = [];
    for (const [key, obj] of this.byKey) {
      const start = from.pos.get(key);
      if (!start) continue;
      obj.userData.from = start.clone();
      obj.userData.to = obj.position.clone();
      obj.position.copy(start);
      movers.push(obj);
    }
    const thinFrom = this.flat ? 1 : 0.42;
    const thinTo = this.flat ? 0.42 : 1;
    this.syncEdges(thinFrom);
    for (const edge of this.edges) {
      if (edge.kind !== 'line') continue;
      edge.opacityFrom = this.flat ? edge.fullOpacity : edge.flatOpacity;
      edge.mesh.material.opacity = edge.opacityFrom;
    }
    this.anim = {
      t0: performance.now(),
      dur: 940,
      movers,
      thinFrom,
      thinTo,
      shotFrom: {
        position: from.camera.clone(),
        target: from.target.clone(),
        far: from.far || 400
      },
      shotTo: shot
    };
    this.controls.enableDamping = false;
  },

  syncEdges(thin) {
    for (const edge of this.edges) {
      const from = this.byKey.get(edge.fromKey);
      const to = this.byKey.get(edge.toKey);
      if (!from || !to) continue;
      if (edge.kind === 'rod') this.placeRod(edge.mesh, from.position, to.position, thin);
      else this.placeLine(edge.mesh, from.position, to.position);
    }
  },

  stepAnimation() {
    const anim = this.anim;
    if (!anim) return;
    const raw = Math.min(1, (performance.now() - anim.t0) / anim.dur);
    const k = raw >= 1 ? 1 : easeInOut(raw);
    for (const obj of anim.movers) obj.position.lerpVectors(obj.userData.from, obj.userData.to, k);
    this.syncEdges(THREE.MathUtils.lerp(anim.thinFrom, anim.thinTo, k));
    this.camera.position.lerpVectors(anim.shotFrom.position, anim.shotTo.position, k);
    this.controls.target.lerpVectors(anim.shotFrom.target, anim.shotTo.target, k);
    this.camera.far = THREE.MathUtils.lerp(anim.shotFrom.far, anim.shotTo.far, k);
    this.camera.updateProjectionMatrix();
    for (const edge of this.edges) {
      if (edge.kind !== 'line') continue;
      const target = this.flat ? edge.flatOpacity : edge.fullOpacity;
      edge.mesh.material.opacity = THREE.MathUtils.lerp(edge.opacityFrom, target, k);
    }
    if (raw >= 1) {
      this.anim = null;
      this.controls.enableDamping = true;
      this.applyViewControls();
    }
  },

  setFlat(next) {
    next = !!next;
    if (this.flat === next && !this.anim) return;
    const from = this.capture();
    this.flat = next;
    try { localStorage.setItem('navigator-tree-flat', this.flat ? '1' : '0'); } catch (err) { /* private mode */ }
    this.refresh({ from });
  },

  applyViewControls() {
    if (!this.controls) return;
    const flat = !!this.flat;
    this.controls.enableRotate = !flat;
    this.controls.mouseButtons.LEFT = flat ? THREE.MOUSE.PAN : THREE.MOUSE.ROTATE;
    if (this.controls.touches) this.controls.touches.ONE = flat ? THREE.TOUCH.PAN : THREE.TOUCH.ROTATE;
    this.controls.zoomToCursor = flat;
    this.controls.enableDamping = !this.anim;
  },

  syncModeButton() {
    const btn = document.getElementById('btn-tree-mode');
    if (!btn) return;
    btn.classList.toggle('active', !!this.flat);
    btn.setAttribute('aria-pressed', this.flat ? 'true' : 'false');
    btn.textContent = this.flat ? '3D view' : '2D tree';
    btn.title = this.flat
      ? 'Fold the branches back into the 3D model'
      : 'Collapse into a flat tree and spread the branches';
  },

  syncLegend() {
    const host = document.getElementById('tree3d-legend');
    if (!host || host.dataset.ready) return;
    host.dataset.ready = '1';
    for (const proof of PROOF) {
      const span = document.createElement('span');
      const swatch = document.createElement('i');
      swatch.style.background = proof.color;
      span.appendChild(swatch);
      span.appendChild(document.createTextNode(proof.name));
      host.appendChild(span);
    }
  },

  billboard() {
    if (!this.camera) return;
    for (const pie of this.pies) pie.quaternion.copy(this.camera.quaternion);
  },

  paint(mesh, on) {
    const mat = mesh.material;
    if (!mat || !mat.emissive) return;
    if (on) {
      mat.emissive.setHex(0x58a6ff);
      mat.emissiveIntensity = mesh.userData.kind === 'rod' ? 0.45 : 0.9;
      return;
    }
    if (mesh.userData.baseEmissive) {
      mat.emissive.copy(mesh.userData.baseEmissive);
      mat.emissiveIntensity = mesh.userData.baseIntensity ?? 0.5;
      return;
    }
    if (mesh.userData.solved) {
      mat.emissive.setHex(mesh.userData.kind === 'rod' ? 0x1f6f32 : 0x2ea043);
      mat.emissiveIntensity = mesh.userData.isCrown ? 0.7 : mesh.userData.kind === 'rod' ? 0.4 : 0.45;
      return;
    }
    if (mesh.userData.working) {
      mat.emissive.setHex(mesh.userData.kind === 'rod' ? 0x3a2458 : 0xbc8cff);
      mat.emissiveIntensity = mesh.userData.kind === 'rod' ? 0.3 : 0.45;
      return;
    }
    mat.emissive.setHex(0x000000);
    mat.emissiveIntensity = 0;
  },

  highlight(id, mirror) {
    const next = id || null;
    if (this.hoverId === next) return;
    this.hoverId = next;
    for (const mesh of this.pick) this.paint(mesh, mesh.userData.id === next);
    if (mirror === false || !window.Tree) return;
    if (next) Tree.reveal(next);
    else Tree.setHovered(null);
  },

  positionLabel() {
    const el = this.labelEl;
    if (!el) return;
    const mesh = this.hoverMesh;
    if (!mesh || !this.hoverId) {
      el.hidden = true;
      this.labelKey = '';
      return;
    }
    const parent = mesh.parent;
    const anchor = parent && parent.userData && parent.userData.id === mesh.userData.id ? parent : mesh;
    const share = shareLabel(anchor.userData.contrib || mesh.userData.contrib);
    const key = this.hoverId + '|' + share;
    if (this.labelKey !== key) {
      this.labelKey = key;
      const node = window.Tree && window.State ? Tree.findNode(State.getTree(), this.hoverId) : null;
      el.replaceChildren();
      const title = document.createElement('div');
      title.textContent = node && node.title ? node.title : this.hoverId;
      el.appendChild(title);
      if (share) {
        const sub = document.createElement('div');
        sub.className = 'tree3d-label-share';
        sub.textContent = share;
        el.appendChild(sub);
      }
    }
    anchor.getWorldPosition(_label);
    const v = _label.project(this.camera);
    if (v.z < -1 || v.z > 1) {
      el.hidden = true;
      return;
    }
    el.hidden = false;
    el.style.left = ((v.x * 0.5 + 0.5) * this.host.clientWidth) + 'px';
    el.style.top = ((-v.y * 0.5 + 0.5) * this.host.clientHeight) + 'px';
  },

  onHover(event) {
    if (!this.camera || event.buttons) return;
    const hit = this.cast(event);
    this.hoverMesh = hit ? hit.object : null;
    this.highlight(hit && hit.object.userData.id);
  },

  cast(event) {
    const rect = this.renderer.domElement.getBoundingClientRect();
    const mouse = new THREE.Vector2(
      ((event.clientX - rect.left) / rect.width) * 2 - 1,
      -((event.clientY - rect.top) / rect.height) * 2 + 1
    );
    const ray = new THREE.Raycaster();
    ray.setFromCamera(mouse, this.camera);
    return ray.intersectObjects(this.pick, false)[0] || null;
  },

  onPick(event) {
    if (!this.camera || !window.NavigatorDetail || !window.Tree || !window.State) return;
    const hit = this.cast(event);
    if (!hit) return;
    const node = Tree.findNode(State.getTree(), hit.object.userData.id);
    if (node) NavigatorDetail.show(node);
  }
};

window.TreeView = TreeView;
try { TreeView.flat = localStorage.getItem('navigator-tree-flat') === '1'; } catch (err) { /* keep 3D */ }
document.addEventListener('DOMContentLoaded', () => TreeView.refresh());
