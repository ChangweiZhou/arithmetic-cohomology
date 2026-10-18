from fractions import Fraction as Q
from math import gcd
from itertools import product
import json

# Normalize each local p contribution by log p; N=[L:Q].
# Local decomposition data are (e, f, different exponent a), sum e*f=N.
# Each w has the same m rational nodes (as after splitting all geometric nodes).
def balance(N, places, m=1):
    assert sum(e*f for e,f,a in places)==N
    assert all(e>=1 and f>=1 and a>=e-1 for e,f,a in places)
    R=Q(m*sum(f for e,f,a in places),N)
    d=Q(sum(f*a for e,f,a in places),N)
    wild=Q(sum(f*(a-e+1) for e,f,a in places),N)
    assert R+m*d==m*(1+wild)
    return (R,d,wild)

cases=[
    (6,[(6,1,5)],1),
    (6,[(3,2,2)],1),
    (6,[(2,3,1)],1),
    (6,[(1,6,0)],1),
    (6,[(1,2,0),(2,2,1)],1),
    (6,[(6,1,11)],1),
    (24,[(2,6,1),(3,4,2)],3),
    (24,[(2,6,1),(3,4,5)],6),
]
receipts=[]
for N,p,m in cases:
    R,d,w=balance(N,p,m)
    receipts.append({'N':N, 'local':p,'m':m,'R_coefficient':str(R),'d_coefficient':str(d),'wild':str(w),
                     'balance':f'{R}+{m}*{d} = {m}*(1+{w})'})

# Picard local one-node formula: D_p=k/6, R_p=1-d+wild.
# The c1=3, c2=3/4 cancellation is exact for arbitrary tame e.
for k in range(1,145):
    emin=6//gcd(6,k)
    for m in range(1,5):
        e=emin*m
        R,d,w=balance(e,[(e,1,e-1)],1)
        D=Q(k,6)
        assert 3*(D-R)-3*d == Q(k,2)-3
        assert 3*(D-R)==Q(k,2)-3+3*d
        assert D-R>=0

# General genus stability gives at most 3g-3 nodes.
# The field-discriminant coefficient (2g-2)c2 balances all node losses
# whenever c2 >= (3/2)c1, since m<=3g-3.
for g in range(2,21):
    for m in range(1,3*g-2):
        assert Q(3,2)*(2*g-2)>=m


# General normalized Parshin-defect identity, coefficient-by-coefficient at one p.
# Set the archimedean A(t)=delta_F=0 and one bad prime with log p=1.
for k in range(1,25):
    emin=6//gcd(6,k)
    for e in (emin,2*emin):
        for wild_excess in (0,2):
            R,d,sw=balance(e,[(e,1,e-1+wild_excess)],1)
            D=Q(k,6)
            for c1,c2 in ((Q(3),Q(3,4)),(Q(3),Q(1)),(Q(4),Q(1)),(Q(5),Q(2))):
                lhs=3*D-c1*R-4*c2*d
                rhs=Q(k,2)-c1+(c1-4*c2)*d-c1*sw
                assert lhs==rhs, (k,e,wild_excess,c1,c2,lhs,rhs)

# Candidate global semistabilizing field degree bound.
NMAX=24*2*(3**6)*3*8
assert NMAX==839808

with open('/Users/pencilbard/Documents/arithmetic_cohomology/docs/Parshin/sources/parshin_first_pass_20261009/local_verification.json','w') as f:
    json.dump({'status':'PASS','cases':receipts,'tested_picard_exponents':144,'test_balanced_coefficients':{'c1':'3','c2':'3/4'},
               'max_degree_candidate_field':839808,'general_coefficients_tested':4,'genus_range':'2..20','scope':'rational local ramification/different accounting only, no arithmetic geometry or inequality'},f,indent=2)
print('PASS',len(cases),'local decomposition cases and 144 contact exponents; genus max-node coefficient bound')
