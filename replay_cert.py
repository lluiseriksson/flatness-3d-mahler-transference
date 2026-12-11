"""
Independent Pure-Stdlib Zero-Float Exact-Q Tree-Certificate Replay Verifier (replay_cert.py).
Independently replays any proof tree dumped by certify_exact_int128.cpp using
Python's arbitrary-precision fractions.Fraction (ZERO floats, ZERO shared C++ code).
Usage: python3 replay_cert.py <class_id> <cert_file> [PB=173] [QB=100]
"""
import ast
import os
import sys
from fractions import Fraction

def audit_self():
    here = os.path.abspath(__file__)
    with open(here, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=here)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call at line {node.lineno}")

def det3(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )

def clip_poly(poly, a, b, c):
    out = []
    n = len(poly)
    for i in range(n):
        j = (i + 1) % n
        ui, vi = poly[i]
        uj, vj = poly[j]
        di = a * ui + b * vi - c
        dj = a * uj + b * vj - c
        if di <= 0:
            out.append((ui, vi))
        if (di < 0 and dj > 0) or (di > 0 and dj < 0):
            t = di / (di - dj)
            out.append((ui + t * (uj - ui), vi + t * (vj - vi)))
    clean = [out[k] for k in range(len(out)) if out[k] != out[k - 1]]
    assert len(clean) >= 3, "Clipped polygon has < 3 vertices!"
    return clean

CLASSES = {
    0:  ([(1,0,0), (0,1,0), (0,0,1)], [(0, -1, 0, 0), (0, 0, -1, 0), (0, -1, 1, 0)]),
    1:  ([(1,0,0), (0,1,0), (-1,-1,2)], []),
    3:  ([(1,0,0), (0,1,0), (0,0,1), (1,-1,-1)], [(0, -1, 1, 0), (0, -1, -2, -1)]),
    4:  ([(1,0,0), (0,1,0), (0,0,1), (1,-1,0)], [(0, 0, -1, 0), (0, -1, 0, Fraction(-1, 2))]),
    5:  ([(1,0,0), (0,1,0), (-1,-1,2), (1,1,-1)], [(3, 2, -1, 1)]),
    8:  ([(1,0,0), (0,1,0), (0,0,1), (1,-1,0), (1,-1,-1)],
         [(3, -1, 0, Fraction(1, 2)), (3, 0, -1, Fraction(-1, 2)), (3, -1, 1, 1)]),
    9:  ([(1,0,0), (0,1,0), (-1,-1,2), (1,0,-1), (1,1,-1)], []),
    11: ([(1,0,0), (0,1,0), (0,0,1), (1,0,-1), (1,-1,0), (1,-1,-1)], [(0, -1, 1, 0), (0, 1, 1, 1)]),
    12: ([(1,0,0), (0,1,0), (-1,-1,2), (0,1,-1), (1,0,-1), (1,1,-1)], [(5, 2, -1, 1)]),
    14: ([(1,0,0), (0,1,0), (-1,-1,2), (0,0,1), (0,1,-1), (1,0,-1), (1,1,-1)],
         [(0, -1, 0, 0), (0, 1, -2, -1), (0, -2, 2, 1)]),
}

def build_root(cid):
    if cid == 15:
        frames = [
            ((Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(1), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1))),
            ((Fraction(0), Fraction(1), Fraction(0)), (Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1))),
            ((Fraction(0), Fraction(-1), Fraction(0)), (Fraction(1), Fraction(1), Fraction(0)), (Fraction(0), Fraction(0), Fraction(1))),
        ]
        B = [
            [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0)), (Fraction(1), Fraction(2)), (Fraction(0), Fraction(2))],
            [(Fraction(0), Fraction(-2)), (Fraction(1), Fraction(-2)), (Fraction(1), Fraction(2)), (Fraction(0), Fraction(2))],
            [(Fraction(0), Fraction(-2)), (Fraction(1), Fraction(-2)), (Fraction(1), Fraction(2)), (Fraction(0), Fraction(2))],
        ]
        return frames, B
    P, cuts = CLASSES[cid]
    frames, B = [], []
    for i, p in enumerate(P):
        c0 = [c for c in range(3) if abs(p[c]) == 1][0]
        c1, c2 = (c0 + 1) % 3, (c0 + 2) % 3
        s0, p1, p2 = p[c0], p[c1], p[c2]
        a0, e1, e2 = [Fraction(0)] * 3, [Fraction(0)] * 3, [Fraction(0)] * 3
        a0[c0] = Fraction(1, s0)
        e1[c1] = Fraction(1); e1[c0] = Fraction(-p1, s0)
        e2[c2] = Fraction(1); e2[c0] = Fraction(-p2, s0)
        Q = [(Fraction(-4), Fraction(-4)), (Fraction(4), Fraction(-4)), (Fraction(4), Fraction(4)), (Fraction(-4), Fraction(4))]
        for j, pj in enumerate(P):
            if j == i: continue
            k0 = sum(a0[r] * pj[r] for r in range(3))
            k1 = sum(e1[r] * pj[r] for r in range(3))
            k2 = sum(e2[r] * pj[r] for r in range(3))
            Q = clip_poly(Q, k1, k2, Fraction(1) - k0)
            Q = clip_poly(Q, -k1, -k2, Fraction(1) + k0)
        frames.append((tuple(a0), tuple(e1), tuple(e2)))
        B.append(Q)
    for fidx, a, b, c in cuts:
        B[fidx] = clip_poly(B[fidx], Fraction(a), Fraction(b), Fraction(c))
    return frames, B

def to3d(frame, u, v):
    a0, e1, e2 = frame
    return (a0[0] + u * e1[0] + v * e2[0], a0[1] + u * e1[1] + v * e2[1], a0[2] + u * e1[2] + v * e2[2])

def replay(cid, cert_path, PB=173, QB=100):
    audit_self()
    Bstar = Fraction(PB, QB)
    det_pvol = Fraction(6, 1) / (Bstar * Bstar * Bstar)
    frames, root_B = build_root(cid)
    m = len(frames)
    stats = {"nodes": 0, "V": 0, "P": 0, "H": 0, "U": 0}
    with open(cert_path, "r", encoding="utf-8") as fh:
        lines = iter(fh)
        stk = [root_B]
        while stk:
            B = stk.pop()
            line = next(lines).strip()
            parts = line.split()
            tag = parts[0]
            stats["nodes"] += 1
            if tag == "S":
                f, ax, mn, md = int(parts[1]), int(parts[2]), int(parts[3]), int(parts[4])
                mid = Fraction(mn, md)
                b1 = list(B); b2 = list(B)
                if ax == 0:
                    b1[f] = clip_poly(B[f], Fraction(1), Fraction(0), mid)
                    b2[f] = clip_poly(B[f], Fraction(-1), Fraction(0), -mid)
                else:
                    b1[f] = clip_poly(B[f], Fraction(0), Fraction(1), mid)
                    b2[f] = clip_poly(B[f], Fraction(0), Fraction(-1), -mid)
                # Push right first so left is popped first (matching DFS order!)
                stk.append(b2)
                stk.append(b1)
            elif tag == "V":
                assert m == 3
                V = [[to3d(frames[i], u, v) for (u, v) in B[i]] for i in range(3)]
                for v0 in V[0]:
                    for v1 in V[1]:
                        for v2 in V[2]:
                            assert abs(det3(v0, v1, v2)) < 1, "Rule V failed!"
                stats["V"] += 1
            elif tag == "P":
                assert m == 3
                V = [[to3d(frames[i], u, v) for (u, v) in B[i]] for i in range(3)]
                sgn = 0
                for v0 in V[0]:
                    for v1 in V[1]:
                        for v2 in V[2]:
                            d = det3(v0, v1, v2)
                            assert d != 0
                            cur_s = 1 if d > 0 else -1
                            if sgn == 0: sgn = cur_s
                            assert cur_s == sgn, "Rule P sign flip!"
                            assert abs(d) > det_pvol, "Rule P threshold failed!"
                stats["P"] += 1
            elif tag == "H":
                z = (int(parts[1]), int(parts[2]), int(parts[3]))
                assert z != (0, 0, 0)
                for i in range(m):
                    for (u, v) in B[i]:
                        a = to3d(frames[i], u, v)
                        assert abs(a[0] * z[0] + a[1] * z[1] + a[2] * z[2]) < 1, "Rule H failed!"
                stats["H"] += 1
            elif tag == "U":
                i, j, k = int(parts[1]), int(parts[2]), int(parts[3])
                uvec = (Fraction(int(parts[4])), Fraction(int(parts[5])), Fraction(int(parts[6])))
                assert uvec != (0, 0, 0)
                Vi = [to3d(frames[i], u, v) for (u, v) in B[i]]
                Vj = [to3d(frames[j], u, v) for (u, v) in B[j]]
                Vk = [to3d(frames[k], u, v) for (u, v) in B[k]]
                sgn = 0
                for ai in Vi:
                    for aj in Vj:
                        for ak in Vk:
                            d = det3(ai, aj, ak)
                            assert d != 0
                            cur_s = 1 if d > 0 else -1
                            if sgn == 0: sgn = cur_s
                            assert cur_s == sgn, "Rule U det sign flip!"
                            c1 = abs(det3(uvec, aj, ak))
                            c2 = abs(det3(ai, uvec, ak))
                            c3 = abs(det3(ai, aj, uvec))
                            assert c1 + c2 + c3 <= Bstar * abs(d), "Rule U bound failed!"
                stats["U"] += 1
            else:
                raise AssertionError(f"Unknown cert tag: {tag}")
        # Verify exact EOF (no trailing unconsumed lines)
        leftover = list(lines)
        assert len(leftover) == 0, f"{len(leftover)} unconsumed cert lines!"
    leaves = stats["V"] + stats["P"] + stats["H"] + stats["U"]
    print(f"[REPLAY PASS] Class #{cid} ({cert_path}): {stats['nodes']} nodes, {leaves} leaves "
          f"(V={stats['V']}, P={stats['P']}, H={stats['H']}, U={stats['U']}) — 100% INDEPENDENT EXACT-Q VERIFIED!")

if __name__ == "__main__":
    cid = int(sys.argv[1])
    path = sys.argv[2]
    PB = int(sys.argv[3]) if len(sys.argv) > 3 else 173
    QB = int(sys.argv[4]) if len(sys.argv) > 4 else 100
    replay(cid, path, PB, QB)
