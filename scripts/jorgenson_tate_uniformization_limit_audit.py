#!/usr/bin/env python3
"""Numerical sanity checks on Tate q-coordinate series and nodal q->0 limit."""
import mpmath as mp
mp.mp.dps=60

def xy(q,z,N=38):
    xs=mp.fsum(q**n*z/(1-q**n*z)**2 for n in range(-N,N+1))
    ys=mp.fsum((q**n*z)**2/(1-q**n*z)**3 for n in range(-N,N+1))
    e=mp.fsum(n*q**n/(1-q**n) for n in range(1,N+1))
    return xs-2*e,ys+e

checks={'q_periodicity':0,'nodal_limit':0}
for z in [mp.mpf('.45'),mp.mpf('1.7')]:
    X0=z/(1-z)**2
    Y0=z**2/(1-z)**3
    old=None
    for q in [mp.mpf('.08'),mp.mpf('.03'),mp.mpf('.008'),mp.mpf('.001')]:
        x,y=xy(q,z)
        xp,yp=xy(q,q*z)
        assert abs(x-xp)<mp.mpf('1e-38')
        assert abs(y-yp)<mp.mpf('1e-38')
        checks['q_periodicity']+=1
        error=abs(x-X0)+abs(y-Y0)
        if old is not None:
            assert error < old
        old=error
        checks['nodal_limit']+=1
print('PASS', checks)
