import { ristretto255 } from '@noble/curves/ed25519.js';
import { p256 } from '@noble/curves/nist.js';
import { sha256 } from '@noble/hashes/sha2.js';
import { sha512 } from '@noble/hashes/sha2.js';
import { bytesToHex, hexToBytes, utf8ToBytes, concatBytes, randomBytes } from '@noble/hashes/utils.js';
const P = ristretto255.Point, L = P.Fn.ORDER, G = P.BASE;
const mod = x => ((x % L) + L) % L;
const toBig = b => BigInt('0x' + bytesToHex(b));
const H = ristretto255.Point.BASE.multiply(1n) && (await import('@noble/curves/ed25519.js')).ristretto255_hasher.hashToCurve(utf8ToBytes('KODEJEJAK-H-v1'));
const mul = (p, k) => { k = mod(k); return k === 0n ? P.ZERO : p.multiply(k); };
export const acak = () => mod(toBig(randomBytes(64)));
export const hs = (...a) => mod(toBig(sha512(concatBytes(...a.map(x => x instanceof P ? x.toBytes() : utf8ToBytes(String(x)+'|'))))));
export const hex = b => bytesToHex(b);
export const hash = b => bytesToHex(sha256(typeof b === 'string' ? utf8ToBytes(b) : b));
export const kom = (v, r) => mul(G, v).add(mul(H, r));
export const norm = t => t.normalize('NFKC').toLowerCase().replace(/\s+/g, ' ').trim();
export const skalarTeks = t => hs('attr', norm(t));
// Schnorr: tahu x sehingga D = x*H
export function buktiH(D, x, ctx) { const k = acak(), A = mul(H, k), c = hs(ctx, D, A); return { A: A.toHex(), z: mod(k + c * x) }; }
export function cekH(D, p, ctx) { const A = P.fromHex(p.A), c = hs(ctx, D, A); return mul(H, p.z).equals(A.add(mul(D, c))); }
// rentang [0,2^n) dengan OR-proof per bit (Cramer dkk.)
export function buktiRentang(v, r, n, ctx) {
  if (v < 0n || v >= (1n << BigInt(n))) return null;
  const out = []; let sisa = r;
  const rs = []; for (let i = 1; i < n; i++) rs[i] = acak();
  for (let i = 1; i < n; i++) sisa = mod(sisa - rs[i] * (1n << BigInt(i))); rs[0] = sisa;
  for (let i = 0; i < n; i++) {
    const b = (v >> BigInt(i)) & 1n, C = kom(b, rs[i]), Y = [C, C.subtract(G)];
    const j = Number(b), s = 1 - j, k = acak(), cs = acak(), zs = acak(), A = [];
    A[j] = mul(H, k); A[s] = mul(H, zs).subtract(mul(Y[s], cs));
    const c = hs(ctx, i, C, A[0], A[1]), cj = mod(c - cs), z = [], cc = [];
    cc[j] = cj; cc[s] = cs; z[j] = mod(k + cj * rs[i]); z[s] = zs;
    out.push({ C: C.toHex(), c0: cc[0], c1: cc[1], z0: z[0], z1: z[1] });
  } return out;
}
export function cekRentang(V, pf, n, ctx) {
  if (!pf || pf.length !== n) return false; let sum = P.ZERO;
  for (let i = 0; i < n; i++) {
    const q = pf[i], C = P.fromHex(q.C), Y1 = C.subtract(G);
    const A0 = mul(H, q.z0).subtract(mul(C, q.c0)), A1 = mul(H, q.z1).subtract(mul(Y1, q.c1));
    if (hs(ctx, i, C, A0, A1) !== mod(q.c0 + q.c1)) return false;
    sum = sum.add(mul(C, 1n << BigInt(i)));
  } return sum.equals(V);
}
export const G_ = G, mulG = v => mul(G, v), titik = h => P.fromHex(h);
export const kunci = () => { const s = p256.utils.randomSecretKey(); return { s, p: bytesToHex(p256.getPublicKey(s)) }; };
export const ttd = (m, s) => bytesToHex(p256.sign(utf8ToBytes(m), s));
export const cekTtd = (sig, m, p) => p256.verify(hexToBytes(sig), utf8ToBytes(m), hexToBytes(p));
// catatan jejak
export function catat({ paket, tahap, versi = 1, pdf, komit, prev, waktu, kunci }) {
  const isi = { paket, tahap, versi, panjang: pdf.length, hash: hash(pdf), komit: komit, prev, waktu, pen: kunci.p };
  const m = JSON.stringify(isi); return { isi, sig: ttd(m, kunci.s), id: hash(m) };
}
// tanam sebagai pembaruan inkremental PDF, byte asli tidak berubah. Mendukung tabel xref biasa dan xref stream
export function tanam(pdf, rec) {
  const t = new TextDecoder('latin1').decode(pdf), m = t.match(/startxref\s+(\d+)\s+%%EOF\s*$/); if (!m) throw Error('akhir berkas tidak baku');
  const sx = +m[1], klasik = /^\s*xref/.test(t.slice(sx, sx + 20)), d = klasik ? t.slice(t.indexOf('trailer', sx)) : t.slice(sx, t.indexOf('stream', sx));
  if (/\/Encrypt/.test(d)) throw Error('PDF terenkripsi');
  const size = +d.match(/\/Size\s+(\d+)/)[1], root = d.match(/\/Root\s+(\d+\s+\d+\s+R)/)[1], ID = (d.match(/\/ID\s*\[[^\]]*\]/) || [''])[0].replace(/[^\x20-\x7e]/g, '');
  const js = JSON.stringify(rec), off = pdf.length + 1;
  const o = `\n${size} 0 obj\n<< /Type /KodeJejak /Length ${js.length} >>\nstream\n${js}\nendstream\nendobj\n`;
  const x = pdf.length + o.length;
  if (klasik) return concatBytes(pdf, utf8ToBytes(o + `xref\n${size} 1\n${String(off).padStart(10, '0')} 00000 n \ntrailer\n<< /Size ${size + 1} /Root ${root} /Prev ${sx} /KodeJejak ${size} 0 R >>\nstartxref\n${x}\n%%EOF\n`));
  const b = new Uint8Array(14); [off, x].forEach((v, k) => { b[k * 7] = 1; new DataView(b.buffer).setUint32(k * 7 + 1, v) });
  const h = hex(b);
  return concatBytes(pdf, utf8ToBytes(o + `${size + 1} 0 obj\n<< /Type /XRef /Size ${size + 2} /Index [${size} 2] /W [1 4 2] /Filter /ASCIIHexDecode /Length ${h.length + 1} /Root ${root} /Prev ${sx} /KodeJejak ${size} 0 R >>\nstream\n${h}>\nendstream\nendobj\nstartxref\n${x}\n%%EOF\n`));
}
// berkas harus persis sama dengan bita asli ditambah jejaknya, tidak boleh ada tambahan lain
export function utuh(file, rec, asli) { let g; try { g = tanam(asli, rec) } catch { return false } return g.length === file.length && g.every((v, k) => v === file[k]); }
export function baca(file) {
  const t = new TextDecoder('latin1').decode(file), i = t.lastIndexOf('/Type /KodeJejak'); if (i < 0) return null;
  const a = t.indexOf('stream\n', i) + 7, b = t.indexOf('\nendstream', a); const rec = JSON.parse(t.slice(a, b));
  return { rec, asli: file.slice(0, rec.isi.panjang) };
}
