module

public import RequestProject.SheafCohomology.P1TwistDinv
public import RequestProject.Arith.QuasiIsoDuality

/-!
# Round 4A, part VII: the status of `p1GlobalCohomologyComplex`

No derived global-section functor `RΓ` is constructed (Mathlib has none, and none is invented
here).  Instead:

* `p1FinitePerfectModel R n` is a *name* for `p1GlobalCohomologyComplex R n`
  `= [R^{(n+1)₊} --0--> R^{(-n-1)₊}]`: **one** finite perfect model of the arithmetic-cohomology
  input, whose cohomology is the actual sheaf cohomology of `O(n)`
  (`p1GlobalCohomologyComplex_computes_sheafCohomology`, Round 3B).
* **(M1)** `p1_arithmeticCohomology_independent_of_model`: for *any* two-term complex `Q` of
  finitely generated free abelian groups (with `R`-action) and any quasi-isomorphism
  `q : Q → p1FinitePerfectModel R n`, the maps `q_*` are isomorphisms
  `H^i_cmp(Q) ≃ H^i_ar(ℙ¹_R, O(n))` (`i = 0, 1, 2`), the dual maps on continuous characters are
  isomorphisms, and the Round-1 dualities of `Q` and of the model are intertwined by `q_*` and by
  the reversed codifferent dual `q†` (which is a quasi-isomorphism on dual cohomology).
* `modelDualityCoeff1/2`: the resulting duality `ContChar(H^i_cmp(Q)) ≃+ H^{2-i}(O(-n-2) ⊗ Dinv)`
  for the model `Q`, which is compatible with (C4) (`modelDualityCoeff1_dualCmp1`, …).

So the arithmetic cohomology and its duality depend only on the quasi-isomorphism class of the
finite two-term model, within the supported scope (two-term complexes of finitely generated free
abelian groups, quasi-isomorphisms in the sense of `IsQuasiIso`).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TensorProduct ArithCoh.SheafCoh ArithCoh.P1Cech

namespace ArithCoh.P1Geom

variable (R : Type u) [CommRing R]

/-- **One finite perfect model** of the arithmetic-cohomology input of `O(n)` on `ℙ¹_R`: the
two-term complex `[R^{(n+1)₊} --0--> R^{(-n-1)₊}]` whose cohomology is the actual sheaf cohomology
of `O(n)`.  It is *not* claimed to be a derived global-section object; any quasi-isomorphic finite
two-term model gives canonically the same arithmetic cohomology and duality (M1). -/
abbrev p1FinitePerfectModel (n : ℤ) : Pn0 R n →ₗ[R] Pn1 R n := p1GlobalCohomologyComplex R n

variable [Module.Free ℤ R] [Module.Finite ℤ R] [TopologicalSpace R] [DiscreteTopology R]
variable {Q0 Q1 : Type*} [AddCommGroup Q0] [AddCommGroup Q1] [Module R Q0] [Module R Q1]
  [Module.Free ℤ Q0] [Module.Finite ℤ Q0] [Module.Free ℤ Q1] [Module.Finite ℤ Q1]
  [TopologicalSpace Q1] [DiscreteTopology Q1] {dQ : Q0 →ₗ[R] Q1}

/-- **(M1) `p1_arithmeticCohomology_independent_of_model`.** Let `Q = [Q⁰ --dQ--> Q¹]` be a
two-term complex of `R`-modules which are finitely generated free abelian groups (`Q¹` discrete),
and `q : Q → p1FinitePerfectModel R n` a quasi-isomorphism.  Then:

1. `q_* : H^i_cmp(Q) → H^i_ar(ℙ¹_R, O(n))` is bijective for `i = 0, 1, 2`;
2. the dual maps `χ ↦ χ ∘ q_*` on continuous characters are bijective (`i = 1, 2`);
3. the Round-1 dualities are intertwined: `Φ_Q(χ ∘ q_*) = H(q†)(Φ_model χ)` in degrees 1, 2;
4. `H(q†)` is bijective on the cohomology of the reversed codifferent duals. -/
theorem p1_arithmeticCohomology_independent_of_model (n : ℤ)
    (q : TwoTermHom dQ (p1FinitePerfectModel R n)) (hq : IsQuasiIso q) :
    (Function.Bijective q.cmp0 ∧ Function.Bijective q.cmp1 ∧ Function.Bijective q.cmp2) ∧
    (Function.Bijective q.dualCmp1 ∧ Function.Bijective q.dualCmp2) ∧
    (∀ χ : ContChar (H1ar R n), compactCone_pontryagin_duality_h1 R dQ (q.dualCmp1 χ) =
      revH1Map R q.f0 q.f1 q.comm (compactCone_pontryagin_duality_h1 R _ χ)) ∧
    (∀ χ : ContChar (H2ar R n), compactCone_pontryagin_duality_h2 R dQ (q.dualCmp2 χ) =
      revH0Map R q.f0 q.f1 q.comm (compactCone_pontryagin_duality_h2 R _ χ)) ∧
    (Function.Bijective (revH1Map R q.f0 q.f1 q.comm) ∧
      Function.Bijective (revH0Map R q.f0 q.f1 q.comm)) :=
  ⟨compactCone_equiv_of_quasiIso q hq, ⟨dualCmp1_bijective hq, dualCmp2_bijective hq⟩,
    compactCone_duality_square_h1 R q, compactCone_duality_square_h2 R q,
    ⟨revH1Map_bijective R hq, revH0Map_bijective R hq⟩⟩

/-- The arithmetic `H^i` computed from the model `Q`: `H¹_cmp(Q) ≃ H¹_ar(ℙ¹_R, O(n))`. -/
def modelEquiv1 (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n)) (hq : IsQuasiIso q) :
    H1cmp (dQ.restrictScalars ℤ) ≃ₗ[ℤ] H1ar R n :=
  compactConeEquiv1 q hq

/-- The arithmetic `H²` computed from the model `Q`: `H²_cmp(Q) ≃ H²_ar(ℙ¹_R, O(n))`. -/
def modelEquiv2 (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n)) (hq : IsQuasiIso q) :
    H2cmp (dQ.restrictScalars ℤ) ≃ₗ[ℤ] H2ar R n :=
  compactConeEquiv2 q hq

variable [Module.Projective R (Dinv ℤ R)]

/-- The degree-1 duality for the model `Q`:
`ContChar(H¹_cmp(Q)) ≃+ H¹(ℙ¹_R, O(-n-2) ⊗ Dinv)`, transported along `q`. -/
def modelDualityCoeff1 (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n))
    (hq : IsQuasiIso q) :
    ContChar (H1cmp (dQ.restrictScalars ℤ)) ≃+ (twistDinvAb R (-n - 2)).H' 1 ⊤ :=
  (dualCompactConeEquiv1 hq).symm.trans (p1ArithDualityCoeff_h1 R n)

/-- The degree-2 duality for the model `Q`:
`ContChar(H²_cmp(Q)) ≃+ H⁰(ℙ¹_R, O(-n-2) ⊗ Dinv)`, transported along `q`. -/
def modelDualityCoeff2 (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n))
    (hq : IsQuasiIso q) :
    ContChar (H2cmp (dQ.restrictScalars ℤ)) ≃+ (twistDinvAb R (-n - 2)).H' 0 ⊤ :=
  (dualCompactConeEquiv2 hq).symm.trans (p1ArithDualityCoeff_h2 R n)

/-- Compatibility of the model duality with (C4): a character `χ` of `H¹_ar` and its pull-back
`χ ∘ q_*` to the model have the same dual class. -/
theorem modelDualityCoeff1_dualCmp1 (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n))
    (hq : IsQuasiIso q) (χ : ContChar (H1ar R n)) :
    modelDualityCoeff1 R n q hq (q.dualCmp1 χ) = p1ArithDualityCoeff_h1 R n χ := by
  rw [modelDualityCoeff1, AddEquiv.trans_apply]
  congr 1
  exact (dualCompactConeEquiv1 hq).symm_apply_apply χ

omit [TopologicalSpace R] [DiscreteTopology R] [Module.Free ℤ Q0] [Module.Finite ℤ Q0]
  [TopologicalSpace Q1] [DiscreteTopology Q1] in
/-- Compatibility of the model duality with (C4) in degree 2. -/
theorem modelDualityCoeff2_dualCmp2 (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n))
    (hq : IsQuasiIso q) (χ : ContChar (H2ar R n)) :
    modelDualityCoeff2 R n q hq (q.dualCmp2 χ) = p1ArithDualityCoeff_h2 R n χ := by
  rw [modelDualityCoeff2, AddEquiv.trans_apply]
  congr 1
  exact (dualCompactConeEquiv2 hq).symm_apply_apply χ

/-- The model duality, evaluated on a pulled-back class, is computed by the Round-1 duality of the
model and the codifferent-dual map `q†`: `Φ_Q(χ ∘ q_*) = H¹(q†)(Φ_model χ)`. -/
theorem modelDuality_round1_compat (n : ℤ) (q : TwoTermHom dQ (p1FinitePerfectModel R n))
    (hq : IsQuasiIso q) (χ : ContChar (H1ar R n)) :
    compactCone_pontryagin_duality_h1 R dQ ((modelDualityCoeff1 R n q hq).symm
        (p1ArithDualityCoeff_h1 R n χ)) =
      revH1Map R q.f0 q.f1 q.comm (compactCone_pontryagin_duality_h1 R _ χ) := by
  rw [← modelDualityCoeff1_dualCmp1 R n q hq χ, AddEquiv.symm_apply_apply]
  exact compactCone_duality_square_h1 R q χ

end ArithCoh.P1Geom
