"""The spinning demo's scenes: a logo turning about its vertical axis like a coin, and a cube with a photo on every side face turning
about its vertical axis, seen straight on. Both are only image commands: at every angle each visible face is an upright rectangle,
the photo stretched to its width, and the logo's back half is a mirrored copy, since the image command does not mirror."""
import math

from . import commands as C


def pixels_of(path, side):
    """A picture file as side x side premultiplied pixels, row by row (needs Pillow); a picture that is not square is cut to a
    square first, centred across and a quarter of the way down, where a portrait's face is."""
    from PIL import Image
    im = Image.open(path).convert('RGBA')
    w, h = im.size
    if w != h:
        m = min(w, h)
        x0, y0 = (w - m) // 2, (h - m) // 4
        im = im.crop((x0, y0, x0 + m, y0 + m))
    im = im.resize((side, side), Image.LANCZOS)
    return [C.rgba(r, g, b, a) for (r, g, b, a) in im.getdata()]


def checker(side):
    """A stand-in for the photo: a two-colour checker with a border, so the stretching shows."""
    out = []
    for y in range(side):
        for x in range(side):
            if min(x, y, side - 1 - x, side - 1 - y) < 3: out.append(C.rgba(240, 240, 240))
            elif (x * 4 // side + y * 4 // side) % 2: out.append(C.rgba(200, 60, 60))
            else: out.append(C.rgba(60, 60, 200))
    return out


def mirrored(px, side):
    return [px[y * side + (side - 1 - x)] for y in range(side) for x in range(side)]


class Scene:
    """The sources buffer, laid out once: the logo, the logo mirrored, the photo, each side x side at its offset."""
    def __init__(self, logo, photo, ls, ps, w=480, h=240, shape='cube'):
        self.w, self.h, self.ls, self.ps, self.shape = w, h, ls, ps, shape
        self.src = logo + mirrored(logo, ls) + photo
        self.off_logo, self.off_back, self.off_photo = 0, ls * ls, 2 * ls * ls

    def frame(self, t):
        """The command buffer for time t in turns of the logo (t = 1 is one full turn; the cube turns a quarter as fast)."""
        w, h, ls, ps = self.w, self.h, self.ls, self.ps
        cmds = [('clear', C.rgba(18, 20, 32)), ('blend', C.OVER)]
        # The logo, a coin turning about its vertical axis.
        th = 2 * math.pi * t
        c = math.cos(th)
        half = int(round(ls * abs(c) / 2))
        cx, cy = w // 4, h // 2
        if half > 0:
            off = self.off_logo if c >= 0 else self.off_back
            cmds.append(('image', off, ls, ls, ls, cx - half, cy - ls // 2, cx + half, cy + ls // 2,
                         0, 0, ls, ls, C.BILINEAR, 255))
        if self.shape == 'pyramid':
            return C.encode(w, h, cmds + self.pyramid(2 * math.pi * t / 4, 3 * w // 4, cy))
        # The cube: side faces at normals phi = a + k * 90 degrees; a face is seen when cos(phi) > 0, centred at s/2 sin(phi),
        # cos(phi) * s wide, and shaded by turning its opacity down as it turns away.
        a = 2 * math.pi * t / 4
        s, cx = ps, 3 * w // 4
        for k in range(4):
            phi = a + k * math.pi / 2
            cp = math.cos(phi)
            if cp <= 0: continue
            mid = cx + s / 2 * math.sin(phi)
            x0, x1 = int(round(mid - s / 2 * cp)), int(round(mid + s / 2 * cp))
            if x1 <= x0: continue
            opa = int(round(255 * (0.35 + 0.65 * cp)))
            cmds.append(('image', self.off_photo, ps, ps, ps, x0, cy - s // 2, x1, cy + s // 2,
                         0, 0, ps, ps, C.BILINEAR, opa))
        return C.encode(w, h, cmds)

    def pyramid(self, a, cx, cy, s=150, ht=150):
        """A square pyramid turning about its vertical axis, seen straight on: each side face seen is a triangle from the apex to two
        base corners on the bottom line, drawn as one-pixel-high strips of the photo, each the photo's row at that height cut to the
        triangle's width there. So the photo is mapped onto the face exactly by the image command, a row at a time."""
        ps, out = self.ps, []
        top, bot = cy - ht // 2, cy + ht // 2
        r = s / math.sqrt(2)
        for k in range(4):
            phi = a + k * math.pi / 2
            cp = math.cos(phi)
            if cp <= 0: continue
            xa, xb = cx + r * math.sin(phi - math.pi / 4), cx + r * math.sin(phi + math.pi / 4)
            opa = int(round(255 * (0.35 + 0.65 * cp)))
            for y in range(top, bot):
                v = (y + 0.5 - top) / (bot - top)
                l, rr = int(round(cx + v * (xa - cx))), int(round(cx + v * (xb - cx)))
                if rr <= l: continue
                sy = min(ps - 1, int(v * ps))
                sx0 = int(round(ps / 2 - v * ps / 2)); sx1 = max(sx0 + 1, int(round(ps / 2 + v * ps / 2)))
                out.append(('image', self.off_photo, ps, ps, ps, l, y, rr, y + 1, sx0, sy, sx1, sy + 1, C.BILINEAR, opa))
        return out


PAGE = r'''<!doctype html>
<html><head><meta charset="utf-8"><title>fahrdraw spin</title>
<style>
body { margin: 0; background: #0b0c14; color: #ececf4; font: 14px ui-monospace, Menlo, monospace; display: flex; flex-direction: column;
       align-items: center; gap: 12px; padding: 24px; }
canvas { width: min(960px, 100%); image-rendering: auto; border-radius: 6px; box-shadow: 0 0 0 1px #2a2d44; }
#bar { display: flex; gap: 24px; flex-wrap: wrap; justify-content: center; }
.v { color: #8b8bff; }
label { cursor: pointer; }
</style></head><body>
<canvas id="c" width="__W__" height="__H__"></canvas>
<div id="bar">
  <span>fps <span class="v" id="fps">-</span></span>
  <span>frame <span class="v" id="ms">-</span> ms</span>
  <span>frames <span class="v" id="n">0</span></span>
  <span>in flight <span class="v">__K__</span></span>
  <label><input type="checkbox" id="chk"> check each frame against the reference</label>
  <span>exact <span class="v" id="ex">-</span></span>
</div>
<div>Every frame is drawn by fahrdraw's tiled kernel on FahrGPU's interpreter, on the CPU.</div>
<script>
const W = __W__, H = __H__, ctx = document.getElementById('c').getContext('2d'), img = ctx.createImageData(W, H);
const $ = id => document.getElementById(id), start = performance.now(), times = [];
let n = 0, exact = 0, checked = 0, lat = 400;
// __K__ frames in flight, each rendered by its own interpreter process, each asked for at the time it will be shown, and shown
// in order. Frames do not depend on each other, so this is the interpreter's speed times the cores, not a shortcut.
const queue = [];
function ask() {
  const t0 = performance.now(), t = (t0 + lat - start) / 4000;   // one turn of the logo every 4 s, at whatever frame rate
  queue.push(fetch('frame?t=' + t + ($('chk').checked ? '&check=1' : '')).then(async r =>
    ({ buf: new Uint8Array(await r.arrayBuffer()), e: r.headers.get('X-Exact'), ms: performance.now() - t0 })));
}
async function loop() {
  while (queue.length < __K__) ask();
  const f = await queue.shift();
  img.data.set(f.buf); ctx.putImageData(img, 0, 0);
  lat = 0.8 * lat + 0.2 * f.ms;
  const now = performance.now(); times.push(now); while (times[0] < now - 2000) times.shift();
  n++; $('n').textContent = n; $('ms').textContent = f.ms.toFixed(0);
  if (times.length > 1) $('fps').textContent = ((times.length - 1) / ((now - times[0]) / 1000)).toFixed(2);
  if (f.e !== null) { checked++; if (f.e === '1') exact++; $('ex').textContent = exact + ' / ' + checked; }
  setTimeout(loop, 0);                                    // not requestAnimationFrame, which a hidden window slows to 1 Hz
}
loop();
</script></body></html>'''


def serve(scene, port, tile=16, k=None):
    """Serve the page and, for each frame?t= request, that frame rendered on the interpreter as RGBA bytes over black."""
    import http.server
    import urllib.parse
    from . import bins as B, interp, kernel, reference
    body = kernel.tiled()
    import os
    k = k or max(1, (os.cpu_count() or 2) // 2)
    page = PAGE.replace('__W__', str(scene.w)).replace('__H__', str(scene.h)).replace('__K__', str(k)).encode()

    class H(http.server.BaseHTTPRequestHandler):
        def log_message(self, *a): pass

        def do_GET(self):
            u = urllib.parse.urlparse(self.path)
            if u.path == '/':
                self.send_response(200); self.send_header('Content-Type', 'text/html; charset=utf-8'); self.end_headers()
                self.wfile.write(page); return
            if u.path != '/frame':
                self.send_response(404); self.end_headers(); return
            q = urllib.parse.parse_qs(u.query)
            words = scene.frame(float(q.get('t', ['0'])[0]))
            bw = B.bins(words, tile, len(scene.src))
            px = interp.run([(words, [0] * (scene.w * scene.h), [bw], bw[3], scene.src)], body)[0]
            out = bytearray()
            for p in px: out += bytes((p & 255, (p >> 8) & 255, (p >> 16) & 255, 255))
            self.send_response(200); self.send_header('Content-Type', 'application/octet-stream')
            if 'check' in q:
                self.send_header('X-Exact', '1' if reference.draw(words, None, scene.src) == px else '0')
            self.end_headers(); self.wfile.write(bytes(out))

    print('fahrdraw spin: http://localhost:%d/' % port, flush=True)
    http.server.ThreadingHTTPServer(('127.0.0.1', port), H).serve_forever()
