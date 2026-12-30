spec, sq = [0, 0, 0, 0], [0, 0]
table = ((0, 1, 2, 3), (2, 2, 3, 2))  # rows: q=1 or order 4; cols: d-type
for q in (0, 2, 4, 6):                 # even q: one rep per coset (partner is XOR 1)
    for d in range(8):
        row = 0 if q == 0 else 1
        col = 0 if d == 0 else 1 if d == 1 else 2 if d < 4 else 3
        spec[table[row][col]] += 1     # 0:(1,1,1,1) 1:(-1 x4) 2:(i,i,-i,-i) 3:(1,1,-1,-1)
        qs = 0 if q == 0 else 1
        ds = 1 if d in (2, 3) else 0
        sq[0 if qs == ds else 1] += 1  # sq[0]: g^2=1; sq[1]: g^2=zeta
order = sum(spec)
sum_g2 = 4 * sq[0] - 4 * sq[1]
sum_chi2 = 16 * spec[0] + 16 * spec[1]
sym, alt = sum_chi2 + sum_g2, sum_chi2 - sum_g2
assert order == 32 and sum(sq) == 32
assert spec == [1, 1, 20, 10] and sq == [12, 20]
assert sum_g2 == -32 and sum_chi2 == 32
assert sym == 0 and alt == 64
print(order, spec[0], spec[1], spec[3], spec[2])
print(sq[0], sq[1], sum_g2, sum_chi2, sym, alt)
