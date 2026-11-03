import RequestProject.Deligne.TwoTermDet

/-!
# Class-level consequences in `Pic R`

The canonical isomorphisms of `DetExact.lean` and `TwoTermDet.lean` give, over an arbitrary
commutative ring, the class-level statements that `DRR/ModuleDet.lean` and
`DRR/LambdaClass.lean` prove over Dedekind domains for Steinitz classes:
* `pic_det_exact`: `[det B] = [det A] · [det C]` (the analogue of `stClass_exact`);
* `pic_det_cone`: `[det P⁰] · [det Q¹] = [det P¹] · [det Q⁰]` for a quasi-isomorphism (the
  analogue of `stClass_cone`, which gives `lambdaClass_eq_of_qiso`).

Identifying `Pic.mk R (det P)` with `stClass R K P` for projective `P` over a Dedekind domain is
not done here.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-- The class of `det P` in `Pic R`. -/
def picDet (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    {n : ℕ} (hP : HasRank (R := R) P n) : CommRing.Pic R :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hP)
  CommRing.Pic.mk R (det (R := R) P n)

variable {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Projective R A]
  [Module.Finite R C] [Module.Projective R C] {i : A →ₗ[R] B} {π : B →ₗ[R] C}

/-- **Multiplicativity of the class of `det`.** -/
theorem pic_det_exact {a c : ℕ} (h : ShortExact i π) (hA : HasRank (R := R) A a)
    (hC : HasRank (R := R) C c) :
    haveI := h.finite; haveI := h.projective
    picDet B (h.hasRank hA hC) = picDet A hA * picDet C hC := by
  haveI := h.finite; haveI := h.projective
  haveI := invertible_of_hasRank_one (hasRank_det _ hA)
  haveI := invertible_of_hasRank_one (hasRank_det _ hC)
  haveI := invertible_of_hasRank_one (hasRank_det _ (h.hasRank hA hC))
  unfold picDet
  rw [← CommRing.Pic.mk_tensor, CommRing.Pic.mk_eq_mk_iff]
  exact ⟨(detMulEquiv h hA hC).symm⟩

variable {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1}
  {p0 p1 q0 q1 : ℕ}

/-- **Quasi-isomorphism invariance of the class**: `[det P⁰][det Q¹] = [det P¹][det Q⁰]`. -/
theorem pic_det_cone [Nontrivial R] (hq : IsQIso d d' f0 f1) (hP0 : HasRank (R := R) P0 p0)
    (hP1 : HasRank (R := R) P1 p1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) :
    picDet P0 hP0 * picDet Q1 hQ1 = picDet P1 hP1 * picDet Q0 hQ0 := by
  haveI := invertible_of_hasRank_one (hasRank_det _ hP0)
  haveI := invertible_of_hasRank_one (hasRank_det _ hP1)
  haveI := invertible_of_hasRank_one (hasRank_det _ hQ0)
  haveI := invertible_of_hasRank_one (hasRank_det _ hQ1)
  unfold picDet
  rw [← CommRing.Pic.mk_tensor, ← CommRing.Pic.mk_tensor, CommRing.Pic.mk_eq_mk_iff]
  exact ⟨TensorProduct.comm R _ _ ≪≫ₗ conePhi hq hP0 hP1 hQ0 hQ1⟩

end ArithCoh.Deligne
