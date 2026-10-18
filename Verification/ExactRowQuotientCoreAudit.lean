import RequestProject.DRR.InsertionMaps.ExactRowQuotientCore

#print axioms ArithCoh.DRR.InsertionMaps.ExactRow.imageQuotientEquiv
#print axioms ArithCoh.DRR.InsertionMaps.ExactRow.imageQuotientEquiv_mk

open ArithCoh.DRR.InsertionMaps

example {R A B C : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (E : ExactRow R A B C) (b : B) :
    E.imageQuotientEquiv ((LinearMap.range E.i).mkQ b) = E.q b :=
  E.imageQuotientEquiv_mk b
