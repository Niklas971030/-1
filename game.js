// Haunted Dorm (Web) - Simplified Mobile Tower Defense
// Author: ChatGPT (GPT-5 Thinking)
// Single-file logic, no external libs. Designed for mobile & GitHub Pages.
//
// Core ideas:
// - Grid-based map
// - Ghosts pathfind to the door/base (A*)
// - Towers (lamp/ward/cannon) with different effects
// - Currency ("sanity") increases over time; Sleep buff doubles income for 10s
// - Can't place blocking towers that fully cut the path
// - Survive waves; lose if base HP <= 0

(function(){
  const canvas = document.getElementById('game');
  const ctx = canvas.getContext('2d');
  const hpEl = document.getElementById('hp');
  const sanityEl = document.getElementById('sanity');
  const waveEl = document.getElementById('wave');
  const timeEl = document.getElementById('time');
  const tutorial = document.getElementById('tutorial');
  const startBtn = document.getElementById('start-btn');
  const sleepBtn = document.getElementById('sleep-btn');
  const sellBtn = document.getElementById('sell-btn');
  const toastEl = document.getElementById('toast');
  const buildButtons = Array.from(document.querySelectorAll('[data-build]'));

  // Responsive scaling for crisp canvas
  function resizeCanvas(){
    const dpr = Math.max(1, Math.min(2, window.devicePixelRatio || 1));
    const rect = canvas.getBoundingClientRect();
    canvas.width = Math.floor(rect.width * dpr);
    canvas.height = Math.floor(rect.height * dpr);
    ctx.setTransform(dpr,0,0,dpr,0,0);
  }
  resizeCanvas();
  window.addEventListener('resize', resizeCanvas);

  // Game constants
  const GRID_COLS = 12;
  const GRID_ROWS = 18;
  const TILE = 28; // virtual tile size (scaled by transform)
  const PADDING = 12;
  let worldW, worldH;

  function computeWorld() {
    const w = canvas.clientWidth;
    const h = canvas.clientHeight;
    const usableW = w - PADDING*2;
    const usableH = h - PADDING*2;
    // scale to fit grid nicely
    const scaleX = usableW / (GRID_COLS * TILE);
    const scaleY = usableH / (GRID_ROWS * TILE);
    const scale = Math.min(scaleX, scaleY);
    worldW = GRID_COLS * TILE * scale;
    worldH = GRID_ROWS * TILE * scale;
    return {scale, offsetX: (w - worldW)/2, offsetY:(h - worldH)/2};
  }

  // Simple RNG
  const rng = (min, max)=> Math.random()*(max-min)+min;

  // Game state
  const state = {
    started:false,
    time:0,
    baseHP:100,
    sanity:0,
    selectedBuild:null,
    selectedCell:null,
    sleepBuff:0,
    wave:1,
    ghosts:[],
    bullets:[],
    towers:[], // {type, col,row, t, cooldown, lvl}
    grid:[],   // 0 empty, 1 wall, 2 tower
    door:{col:1,row:Math.floor(GRID_ROWS/2)}, // entrance near left
    base:{col:2,row:Math.floor(GRID_ROWS/2)},
    spawnPoints:[],
    inputBlocked:false,
  };

  // Initialize grid with some dorm-room like walls
  function initGrid(){
    state.grid = Array.from({length:GRID_ROWS}, ()=> Array(GRID_COLS).fill(0));
    // Outer walls
    for(let r=0;r<GRID_ROWS;r++){
      state.grid[r][0] = 1;
      state.grid[r][GRID_COLS-1] = 1;
    }
    for(let c=0;c<GRID_COLS;c++){
      state.grid[0][c] = 1;
      state.grid[GRID_ROWS-1][c] = 1;
    }
    // Corridor layout
    for(let r=2;r<GRID_ROWS-2;r+=4){
      for(let c=3;c<GRID_COLS-2;c++){
        if(c%5!==0) state.grid[r][c] = 1;
      }
    }
    // Ensure door & base empty
    state.grid[state.door.row][state.door.col] = 0;
    state.grid[state.base.row][state.base.col] = 0;

    // Spawn points at right edge openings
    state.spawnPoints = [];
    for(let r=1;r<GRID_ROWS-1;r++){
      if(state.grid[r][GRID_COLS-2]===0) state.spawnPoints.push({col:GRID_COLS-2,row:r});
    }
  }

  // A* pathfinding
  function findPath(start, goal){
    const key = (c,r)=> `${c},${r}`;
    const inBounds = (c,r)=> c>=0&&c<GRID_COLS&&r>=0&&r<GRID_ROWS;
    const passable = (c,r)=> state.grid[r][c]!==1 && state.grid[r][c]!==2; // allow empty only

    const open = new Set([key(start.col,start.row)]);
    const came = new Map();
    const g = new Map([[key(start.col,start.row), 0]]);
    const f = new Map([[key(start.col,start.row), Math.abs(goal.col-start.col)+Math.abs(goal.row-start.row)]]);

    function neighbors(c,r){
      return [[1,0],[-1,0],[0,1],[0,-1]].map(([dc,dr])=>({c:c+dc,r:r+dr}))
        .filter(p=> inBounds(p.c,p.r) && passable(p.c,p.r));
    }

    while(open.size){
      // get node with lowest f
      let curKey = null, curF = Infinity;
      for(const k of open){
        const val = f.get(k) ?? Infinity;
        if(val < curF){ curF = val; curKey = k; }
      }
      const [cc,rr] = curKey.split(',').map(Number);
      if(cc===goal.col && rr===goal.row){
        // reconstruct
        const path = [{col:cc,row:rr}];
        let ck = curKey;
        while(came.has(ck)){
          ck = came.get(ck);
          const [pc,pr] = ck.split(',').map(Number);
          path.push({col:pc,row:pr});
        }
        path.reverse();
        return path;
      }
      open.delete(curKey);
      const gn = g.get(curKey) ?? Infinity;
      for(const nb of neighbors(cc,rr)){
        const nk = key(nb.c, nb.r);
        const newG = gn + 1;
        if(newG < (g.get(nk) ?? Infinity)){
          came.set(nk, curKey);
          g.set(nk, newG);
          const h = Math.abs(nb.c-goal.col)+Math.abs(nb.r-goal.row);
          f.set(nk, newG + h);
          open.add(nk);
        }
      }
    }
    return null;
  }

  // Placement rules: cannot block all paths
  function canPlace(col,row){
    if(state.grid[row][col]!==0) return false;
    // Tentatively set tower and test path
    state.grid[row][col] = 2;
    const path = findPath(state.spawnPoints[0] ?? state.door, state.base);
    state.grid[row][col] = 0;
    return !!path;
  }

  // Towers
  const TOWERS = {
    lamp:{cost:20, range:3.5, cooldown:0.7, dmg:6, color:'#fde68a'},
    ward:{cost:35, range:2.8, cooldown:1.2, dmg:3, slow:0.45, color:'#93c5fd'},
    cannon:{cost:55, range:4.2, cooldown:1.8, dmg:16, color:'#fca5a5', splash:1.0},
  };

  // Ghost stats per wave
  function ghostForWave(w){
    const baseHP = 30 + w*10;
    const spd = 1.1 + w*0.05;
    return {hp: baseHP, speed: spd, reward: 8 + Math.floor(w*1.2)};
  }

  function spawnWave(){
    const count = 3 + state.wave*2;
    for(let i=0;i<count;i++){
      const sp = state.spawnPoints[Math.floor(rng(0, state.spawnPoints.length))] || {col:GRID_COLS-2,row:Math.floor(GRID_ROWS/2)};
      const gdef = ghostForWave(state.wave);
      state.ghosts.push({
        col: sp.col, row: sp.row, x: sp.col+0.5, y: sp.row+0.5, // center in tile coords
        hp: gdef.hp, maxHP:gdef.hp,
        speed: gdef.speed,
        slow: 0,
        reward: gdef.reward,
        path: findPath(sp, state.base) || [],
        pathIndex: 0,
        t: 0,
        boss: (state.wave%5===0 && i===0)
      });
    }
  }

  // UI helpers
  function showToast(msg, ms=1200){
    toastEl.textContent = msg;
    toastEl.style.display = 'block';
    clearTimeout(showToast._t);
    showToast._t = setTimeout(()=> toastEl.style.display='none', ms);
  }

  // Input handling
  function screenToCell(px,py){
    const {scale, offsetX, offsetY} = computeWorld();
    const gx = (px - offsetX) / (TILE*scale);
    const gy = (py - offsetY) / (TILE*scale);
    const col = Math.floor(gx);
    const row = Math.floor(gy);
    if(col>=0&&col<GRID_COLS&&row>=0&&row<GRID_ROWS) return {col,row};
    return null;
  }

  canvas.addEventListener('pointerdown', (e)=>{
    if(state.inputBlocked) return;
    const rect = canvas.getBoundingClientRect();
    const cell = screenToCell(e.clientX - rect.left, e.clientY - rect.top);
    if(!cell) return;

    // If build mode
    if(state.selectedBuild){
      const t = TOWERS[state.selectedBuild];
      if(!t) return;
      if(state.sanity < t.cost){ showToast('理智不足'); return; }
      if(!canPlace(cell.col, cell.row)){ showToast('放置失败：不能完全封路'); return; }
      // place
      state.sanity -= t.cost;
      state.towers.push({type:state.selectedBuild, col:cell.col, row:cell.row, cooldown:0, lvl:1});
      state.grid[cell.row][cell.col] = 2;
      // Repath all ghosts
      for(const g of state.ghosts){
        g.path = findPath({col:Math.floor(g.x),row:Math.floor(g.y)}, state.base) || [];
        g.pathIndex = 0;
      }
      showToast('已建造：'+(state.selectedBuild==='lamp'?'灯塔':state.selectedBuild==='ward'?'法阵':'加农'));
      return;
    }

    // Select cell for selling
    state.selectedCell = cell;
  });

  // Build bar
  buildButtons.forEach(btn=>{
    btn.addEventListener('click', ()=>{
      const kind = btn.getAttribute('data-build');
      if(state.selectedBuild === kind){
        state.selectedBuild = null;
        showToast('取消建造');
      }else{
        state.selectedBuild = kind;
        showToast('选择建造：'+(kind==='lamp'?'灯塔':kind==='ward'?'法阵':'加农'));
      }
    });
  });

  // Sleep buff
  let sleepCooldown = 0;
  sleepBtn.addEventListener('click', ()=>{
    if(sleepCooldown>0){ showToast('冷却中…'); return; }
    state.sleepBuff = 10; // seconds
    sleepCooldown = 22;
    showToast('进入睡眠：+100%收入（10秒）');
  });

  sellBtn.addEventListener('click', ()=>{
    if(!state.selectedCell){ showToast('未选中格子'); return; }
    const {col,row} = state.selectedCell;
    const idx = state.towers.findIndex(t=> t.col===col && t.row===row);
    if(idx===-1){ showToast('此处无建筑'); return; }
    const t = state.towers[idx];
    const refund = Math.floor((TOWERS[t.type].cost)*0.6);
    state.towers.splice(idx,1);
    state.grid[row][col] = 0;
    state.sanity += refund;
    // re-path
    for(const g of state.ghosts){
      g.path = findPath({col:Math.floor(g.x),row:Math.floor(g.y)}, state.base) || [];
      g.pathIndex = 0;
    }
    showToast('已卖出，返还¥'+refund);
  });

  // Start
  startBtn.addEventListener('click', ()=>{
    tutorial.style.display = 'none';
    state.started = true;
    initGrid();
    spawnWave();
  });

  // Update loop
  let lastTime = performance.now();
  function loop(now){
    const dt = Math.min(0.05, (now - lastTime)/1000);
    lastTime = now;
    if(state.started){
      update(dt);
      draw();
    }else{
      draw(); // draw idle map?
    }
    requestAnimationFrame(loop);
  }
  requestAnimationFrame(loop);

  // Update
  let incomeTimer = 0;
  let waveTimer = 0;
  function update(dt){
    state.time += dt;
    // income
    incomeTimer += dt;
    if(incomeTimer >= 1){
      incomeTimer = 0;
      const baseIncome = 3;
      const bonus = state.sleepBuff>0 ? 2.0 : 1.0;
      state.sanity += Math.floor(baseIncome * bonus);
    }
    if(state.sleepBuff>0){
      state.sleepBuff -= dt;
      if(state.sleepBuff<=0) state.sleepBuff=0;
    }
    if(sleepCooldown>0) sleepCooldown -= dt;

    // waves
    waveTimer += dt;
    if(waveTimer >= 25){ // every 25s
      waveTimer = 0;
      state.wave++;
      spawnWave();
    }

    // ghosts movement
    for(const g of state.ghosts){
      if(!g.path || g.path.length===0){
        g.path = findPath({col:Math.floor(g.x),row:Math.floor(g.y)}, state.base) || [];
        g.pathIndex = 0;
      }
      const speed = g.speed * (g.slow>0 ? 0.5 : 1.0);
      g.slow = Math.max(0, g.slow - dt);
      // move along path
      if(g.path && g.pathIndex < g.path.length){
        const target = g.path[g.pathIndex];
        const tx = target.col + 0.5;
        const ty = target.row + 0.5;
        const dx = tx - g.x;
        const dy = ty - g.y;
        const dist = Math.hypot(dx,dy);
        if(dist < 0.02){
          g.pathIndex++;
        }else{
          const vx = dx / dist;
          const vy = dy / dist;
          g.x += vx * speed * dt;
          g.y += vy * speed * dt;
        }
      }
      // reached base?
      const dBase = Math.hypot(g.x - (state.base.col+0.5), g.y - (state.base.row+0.5));
      if(dBase < 0.45){
        state.baseHP -= g.boss ? 18 : 8;
        g.hp = 0;
      }
    }
    // remove dead ghosts & rewards
    state.ghosts = state.ghosts.filter(g=>{
      if(g.hp<=0){
        state.sanity += g.reward;
        screenFlash(0.08);
        return false;
      }
      return true;
    });
    if(state.baseHP<=0){
      gameOver();
    }

    // towers fire
    for(const t of state.towers){
      t.cooldown = Math.max(0, t.cooldown - dt);
      if(t.cooldown<=0){
        // find target in range
        const tx = t.col+0.5, ty = t.row+0.5;
        const def = TOWERS[t.type];
        let target = null, minDist=Infinity;
        for(const g of state.ghosts){
          const d = Math.hypot(g.x-tx, g.y-ty);
          if(d <= def.range && d < minDist){
            minDist = d; target = g;
          }
        }
        if(target){
          t.cooldown = def.cooldown;
          state.bullets.push({
            x:tx, y:ty, vx:(target.x-tx)/minDist*7, vy:(target.y-ty)/minDist*7,
            dmg:def.dmg, color:def.color, splash:def.splash||0, slow:def.slow||0, life:1.2
          });
        }
      }
    }

    // bullets
    for(const b of state.bullets){
      b.x += b.vx*dt;
      b.y += b.vy*dt;
      b.life -= dt;
      // collision check against nearest ghost
      for(const g of state.ghosts){
        const d = Math.hypot(g.x-b.x, g.y-b.y);
        if(d<0.35){
          if(b.splash>0){
            for(const g2 of state.ghosts){
              const d2 = Math.hypot(g2.x-b.x, g2.y-b.y);
              if(d2 <= b.splash + 0.35){
                g2.hp -= b.dmg * 0.8;
              }
            }
          }else{
            g.hp -= b.dmg;
          }
          if(b.slow>0) g.slow = Math.max(g.slow, 0.9); // slow for ~0.9s
          b.life = 0;
          break;
        }
      }
    }
    state.bullets = state.bullets.filter(b=> b.life>0);

    // HUD
    hpEl.textContent = Math.max(0, state.baseHP|0);
    sanityEl.textContent = state.sanity|0;
    waveEl.textContent = state.wave;
    timeEl.textContent = fmtTime(state.time);
  }

  function fmtTime(t){
    const m = Math.floor(t/60).toString().padStart(2,'0');
    const s = Math.floor(t%60).toString().padStart(2,'0');
    return `${m}:${s}`;
  }

  // VFX
  let flashTime = 0;
  function screenFlash(amount){
    flashTime = Math.min(0.2, flashTime + amount);
  }

  // Draw
  function draw(){
    const {scale, offsetX, offsetY} = computeWorld();
    ctx.save();
    ctx.clearRect(0,0,canvas.width,canvas.height);

    // vignette bg
    ctx.fillStyle = '#070709';
    ctx.fillRect(0,0,canvas.clientWidth,canvas.clientHeight);

    ctx.translate(offsetX, offsetY);
    ctx.scale(scale, scale);

    // grid
    for(let r=0;r<GRID_ROWS;r++){
      for(let c=0;c<GRID_COLS;c++){
        const x = c*TILE, y = r*TILE;
        const cell = state.grid[r]?.[c] ?? 0;
        // floor
        ctx.fillStyle = (r%2===0&&c%2===0)?'#0b0b12':'#0c0c14';
        ctx.fillRect(x, y, TILE, TILE);

        // subtle door aura
        if(c===state.door.col && r===state.door.row){
          radial(x+TILE/2,y+TILE/2, TILE*0.6, 'rgba(236,72,153,.08)');
        }

        // walls
        if(cell===1){
          ctx.fillStyle = '#11131a';
          ctx.fillRect(x, y, TILE, TILE);
          ctx.strokeStyle = 'rgba(255,255,255,.04)';
          ctx.strokeRect(x+0.5, y+0.5, TILE-1, TILE-1);
        }

        // base
        if(c===state.base.col && r===state.base.row){
          ctx.fillStyle = '#1f2937';
          roundRect(x+2, y+2, TILE-4, TILE-4, 6, true, false);
          ctx.fillStyle = '#ef4444';
          ctx.fillRect(x+6, y+TILE-8, (TILE-12)*Math.max(0,state.baseHP)/100, 3);
        }

        // door
        if(c===state.door.col && r===state.door.row){
          ctx.fillStyle = '#111827';
          roundRect(x+4, y+4, TILE-8, TILE-8, 4, true, false);
          ctx.strokeStyle = 'rgba(239,68,68,.4)';
          ctx.strokeRect(x+5.5,y+5.5,TILE-11, TILE-11);
        }
      }
    }

    // towers
    for(const t of state.towers){
      const def = TOWERS[t.type];
      const x = t.col*TILE, y = t.row*TILE;
      // range
      ctx.globalAlpha = 0.08;
      ctx.fillStyle = def.color;
      ctx.beginPath();
      ctx.arc(x+TILE/2, y+TILE/2, def.range*TILE, 0, Math.PI*2);
      ctx.fill();
      ctx.globalAlpha = 1;
      // body
      ctx.fillStyle = '#161a23';
      roundRect(x+4, y+4, TILE-8, TILE-8, 6, true, false);
      // core
      ctx.fillStyle = def.color;
      roundRect(x+10, y+10, TILE-20, TILE-20, 4, true, false);
    }

    // bullets
    for(const b of state.bullets){
      ctx.fillStyle = b.color;
      ctx.beginPath();
      ctx.arc(b.x*TILE, b.y*TILE, 3, 0, Math.PI*2);
      ctx.fill();
    }

    // ghosts
    for(const g of state.ghosts){
      const gx = g.x*TILE, gy = g.y*TILE;
      ctx.fillStyle = g.boss ? '#fb7185' : '#c084fc';
      ctx.beginPath();
      ctx.arc(gx, gy, g.boss?9:7, 0, Math.PI*2);
      ctx.fill();
      // eyes
      ctx.fillStyle = '#111015';
      ctx.fillRect(gx-3, gy-2, 2,2);
      ctx.fillRect(gx+1, gy-2, 2,2);
      // hp bar
      ctx.fillStyle = 'rgba(0,0,0,.5)';
      ctx.fillRect(gx-10, gy-13, 20, 3);
      ctx.fillStyle = '#22c55e';
      ctx.fillRect(gx-10, gy-13, 20*(g.hp/Math.max(1,g.maxHP)), 3);
    }

    // selected cell highlight
    if(state.selectedBuild || state.selectedCell){
      const cell = state.selectedCell;
      if(cell){
        ctx.strokeStyle = 'rgba(255,255,255,.5)';
        ctx.lineWidth = 1;
        ctx.strokeRect(cell.col*TILE+1, cell.row*TILE+1, TILE-2, TILE-2);
      }
    }

    // flash overlay on kills
    if(flashTime>0){
      ctx.save();
      ctx.globalAlpha = Math.min(0.35, flashTime*2);
      ctx.fillStyle = 'rgba(220,38,38,.45)';
      ctx.fillRect(-offsetX, -offsetY, canvas.clientWidth, canvas.clientHeight);
      ctx.restore();
      flashTime = Math.max(0, flashTime - 0.02);
    }

    ctx.restore();
  }

  function radial(cx,cy,r, color){
    const g = ctx.createRadialGradient(cx,cy,0,cx,cy,r);
    g.addColorStop(0, color);
    g.addColorStop(1, 'transparent');
    ctx.fillStyle = g;
    ctx.beginPath();
    ctx.arc(cx,cy,r,0,Math.PI*2);
    ctx.fill();
  }
  function roundRect(x,y,w,h,r,fill,stroke){
    ctx.beginPath();
    ctx.moveTo(x+r,y);
    ctx.arcTo(x+w,y,x+w,y+h,r);
    ctx.arcTo(x+w,y+h,x,y+h,r);
    ctx.arcTo(x,y+h,x,y,r);
    ctx.arcTo(x,y,x+w,y,r);
    if(fill) ctx.fill();
    if(stroke) ctx.stroke();
  }

  function gameOver(){
    state.inputBlocked = true;
    showToast('你输了！已被入侵…');
    setTimeout(()=>{
      // reset
      Object.assign(state, {
        started:false, time:0, baseHP:100, sanity:0, selectedBuild:null, selectedCell:null,
        sleepBuff:0, wave:1, ghosts:[], bullets:[], towers:[], grid:[]
      });
      initGrid();
      tutorial.style.display = 'flex';
      state.inputBlocked = false;
    }, 1300);
  }

  // Prepare initial grid for splash screen
  initGrid();
  draw();

})();
