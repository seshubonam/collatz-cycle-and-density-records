#!/usr/bin/env python3
"""
Independent 256-Bit Interval-Arithmetic (mpmath.iv) Floor-Weight Auditor
for Krasikov-Lagarias 128-Bit Integer Certification (k = 11..24).

Verifies that every hardcoded integer weight W_j in krasikov_k24_u16_gs.c
satisfies W_j <= floor(10^15 * w_j(alpha)) strictly inside certified 256-bit
interval enclosures (no interval straddles an integer boundary).
"""
from mpmath import iv, mp

iv.prec = 256
Q = iv.mpf(10**15)

TABLES = [
    ("W11",      "0.8415", [311434353892368, 96991356784357, 784989871392114, 244472813409056, 438073832084094, 1406632976127909]),
    ("W18",      "0.9025", [286181040149671, 81899587741147, 771334559375500, 220741326505468, 412632298561393, 1441857568012155]),
    ("W21",      "0.9195", [279515462741465, 78128893911575, 767571483598024, 214548098425055, 405809071129828, 1451830489625460]),
    ("W23",      "0.9295", [275667290767228, 75992455198943, 765366491251029, 210986507087190, 401848233330238, 1457729106024248]),
    ("W24_9325", "0.9325", [274523203446762, 75362989230672, 764706229555026, 209929603833141, 400667537765691, 1459503359771160]),
    ("W24_9330", "0.9330", [274332984394810, 75258586326963, 764596241329159, 209753968740883, 400471092718504, 1459799278610115]),
    ("W24_9333", "0.9333", [274218916235461, 75196014021350, 764530255987231, 209648658226038, 400353271924849, 1459976858711971]),
    ("W24_9335", "0.9335", [274142897146973, 75154328056136, 764486268922973, 209578480591624, 400274743987222, 1460095257447533]),
]

def main():
    print("=== 256-BIT mpmath.iv KRASIKOV-LAGARIAS FLOOR-WEIGHT AUDITOR ===")
    ln2 = iv.log(iv.mpf(2))
    ln32 = iv.log(iv.mpf(3) / iv.mpf(2))
    for name, alpha_str, W in TABLES:
        a = iv.mpf(alpha_str)
        c2 = iv.exp(-a * ln2)
        c32 = iv.exp(a * ln32)
        exact = [c2**2, c2**4, c32 * c2, c32 * (c2**3), c32 * (c2**2), c32]
        diffs = []
        for j, (w_iv, w_u) in enumerate(zip(exact, W)):
            prod = Q * w_iv
            lo = int(mp.floor(prod.a))
            hi = int(mp.floor(prod.b))
            assert lo == hi, f"Interval straddle at {name}[{j}]: lo={lo}, hi={hi}"
            assert w_u <= lo, f"Floor violation at {name}[{j}]: {w_u} > {lo}"
            diffs.append(w_u - lo)
        print(f"  {name:10s} alpha={alpha_str}: STRICT_FLOOR_PASS diffs={diffs}")
    print("=== ALL 8 WEIGHT TABLES (48/48 WEIGHTS) STRICTLY CERTIFIED ===")

if __name__ == "__main__":
    main()
