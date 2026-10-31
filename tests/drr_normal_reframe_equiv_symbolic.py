"""Universal polynomial identities for Cartier normal-dual unit reframing.

Work in the free commutative ring
Q[u,v,U,V]/(u*U-1,v*V-1), with formal units u,v and inverses U,V.
Every zero Groebner remainder is a symbolic certificate in this
universal coefficient algebra. This is NOT a Lean kernel proof and
does not construct the original conormal module.
"""
from sympy import QQ, groebner, symbols

u, v, U, V, frame, a, b = symbols("u v U V frame a b")
G = groebner([u*U - 1, v*V - 1], u, v, U, V, frame, a, b,
             order="lex", domain=QQ)


def check(expr):
    quotients, remainder = G.reduce(expr.expand())
    assert remainder == 0, (expr, remainder)


# Residue-unit maps and their strict inverses on arbitrary dual frames.
check((u*U - 1)*frame)
check((U*u - 1)*frame)
check(u*(U*frame) - frame)
check(U*(u*frame) - frame)

# Two-unit cocycle and the inverse of the product.
check((U*V - V*U)*frame)
check(((u*v)*(U*V) - 1)*frame)
check(((U*V)*(u*v) - 1)*frame)

# Genuine linearity of the inverse-unit normal-dual map on sums.
check(U*(a*frame + b*frame) - a*U*frame - b*U*frame)
check(u*(a*frame + b*frame) - a*u*frame - b*u*frame)

# The defining-equation conormal scales by u while its dual scales by U.
check((u*frame)*(U*a) - frame*a)
check((u*v*frame)*(U*V*a) - frame*a)

print("PASS: 11 exact universal Groebner remainder identities for normal dual unit equivalence")
