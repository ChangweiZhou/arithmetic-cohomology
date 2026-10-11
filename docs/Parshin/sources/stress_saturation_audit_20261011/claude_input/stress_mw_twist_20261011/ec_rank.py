import cypari2; pari=cypari2.Pari(); pari.allocatemem(2*10**9)
# quartic y^2 = 1 - 432 a^4  <->  J: v^2 = u^3 + 1728 u,  a = 2u/v
E=pari('ellinit([0,0,0,1728,0])')
print("J: v^2=u^3+1728u  conductor",pari.ellglobalred(E)[0], " analytic rank", pari.ellanalyticrank(E)[0])
r=pari.ellrank(E); print("ellrank [r_lo, r_hi, ...]:", r[0], r[1], " gens:", r[3])
# twists c: c y^2 = 432 a^4 - 1  has Jacobian v^2 = u^3 + 1728 c^2 u ; need a rational point on the quartic too
for c in [-1,2,5,-7,-10,11,-13,14,-19,-22,23,26,29,-31,-34,-37,38,41,-43,-46,47]:
    Ec=pari(f'ellinit([0,0,0,1728*{c}^2,0])')
    ar=pari.ellanalyticrank(Ec)[0]
    pts=pari(f'hyperellratpoints({c}*(432*x^4-1),[10^3,10^3])')
    print(f"c={c:4}: analytic rank {ar}, small points on (cy)^2=c(432a^4-1): {[str(p) for p in pts][:4]}")
