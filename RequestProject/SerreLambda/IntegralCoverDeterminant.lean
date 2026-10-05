module

public import RequestProject.SerreLambda.IntegralModelDeterminant
public import RequestProject.BaseLinear.SchemeAction

/-! Actual integral determinant comparison along geometric cover refinements.
The comparison is a lift of the original restriction chain map of Čech
complexes. Its uniqueness and composition are chain-homotopy statements.
Compatibility of Serre trace with this comparison is a separate obligation. -/

@[expose] public section
noncomputable section
universe u v

namespace ArithCoh.SerreLambda

section Along

variable {R : Type u} [CommRing R]
  {C0 C1 D0 D1 E0 E1 : Type u}
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D0] [Module R D0] [AddCommGroup D1] [Module R D1]
  [AddCommGroup E0] [Module R E0] [AddCommGroup E1] [Module R E1]
  {dC : C0 →ₗ[R] C1} {dD : D0 →ₗ[R] D1} {dE : E0 →ₗ[R] E1}
  (M : FiniteProjectiveModel R dC) (N : FiniteProjectiveModel R dD)
  (T : FiniteProjectiveModel R dE)

/-- Lift the specified geometric chain map, rather than an abstract map
obtained by choosing isomorphisms of its two cohomology modules. -/
theorem modelComparisonAlong_exists (u : TwoTermHom dC dD) :
    ∃ f : TwoTermHom M.d N.d,
      Nonempty (TwoTermHomotopy (N.toC.comp f) (u.comp M.toC)) :=
  exists_lift_of_quasiIso (u.comp M.toC) N.toC N.quasiIso

def modelComparisonAlong (u : TwoTermHom dC dD) : TwoTermHom M.d N.d :=
  (modelComparisonAlong_exists M N u).choose

def modelComparisonAlong_homotopy (u : TwoTermHom dC dD) :
    TwoTermHomotopy (N.toC.comp (modelComparisonAlong M N u)) (u.comp M.toC) :=
  (modelComparisonAlong_exists M N u).choose_spec.some

theorem modelComparisonAlong_isQuasiIso (u : TwoTermHom dC dD) (hu : IsQuasiIso u) :
    IsQuasiIso (modelComparisonAlong M N u) :=
  isQuasiIso_of_comp_homotopy (hu.comp M.quasiIso) N.quasiIso _
    (modelComparisonAlong_homotopy M N u)

theorem modelComparisonAlong_unique (u : TwoTermHom dC dD)
    (f : TwoTermHom M.d N.d)
    (H : TwoTermHomotopy (N.toC.comp f) (u.comp M.toC)) :
    Nonempty (TwoTermHomotopy f (modelComparisonAlong M N u)) :=
  homotopy_of_comp_homotopy N.quasiIso f (modelComparisonAlong M N u)
    (H.trans (modelComparisonAlong_homotopy M N u).symm)

theorem modelComparisonAlong_comp (u : TwoTermHom dC dD) (v : TwoTermHom dD dE) :
    Nonempty (TwoTermHomotopy
      ((modelComparisonAlong N T v).comp (modelComparisonAlong M N u))
      (modelComparisonAlong M T (v.comp u))) := by
  apply modelComparisonAlong_unique
  exact (modelComparisonAlong_homotopy N T v).compRight.trans
    (modelComparisonAlong_homotopy M N u).compLeft

theorem modelComparisonAlong_homotopic {u v : TwoTermHom dC dD}
    (H : TwoTermHomotopy u v) :
    Nonempty (TwoTermHomotopy (modelComparisonAlong M N u)
      (modelComparisonAlong M N v)) := by
  apply modelComparisonAlong_unique
  exact (modelComparisonAlong_homotopy M N u).trans H.compRight

theorem modelComparisonAlong_id :
    Nonempty (TwoTermHomotopy (TwoTermHom.id M.d)
      (modelComparisonAlong M M (TwoTermHom.id dC))) := by
  apply modelComparisonAlong_unique
  exact TwoTermHomotopy.refl M.toC

variable {K : Type v} [Field K] [Algebra R K] [FaithfulSMul R K]
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)
  (s0 : IntegralDeterminantData R K T.P0) (s1 : IntegralDeterminantData R K T.P1)

/-- Integral determinant transport along the actual geometric quasi-isomorphism. -/
def modelDeterminantAlong (u : TwoTermHom dC dD) (hu : IsQuasiIso u) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  twoTermDetTransport p0 p1 q0 q1 (modelComparisonAlong M N u)
    (modelComparisonAlong_isQuasiIso M N u hu)

theorem modelDeterminantAlong_unique (u : TwoTermHom dC dD) (hu : IsQuasiIso u)
    (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f)
    (H : TwoTermHomotopy (N.toC.comp f) (u.comp M.toC)) :
    twoTermDetTransport p0 p1 q0 q1 f hf =
      modelDeterminantAlong M N p0 p1 q0 q1 u hu := by
  obtain ⟨h⟩ := modelComparisonAlong_unique M N u f H
  exact (twoTermDetTransport_homotopy p0 p1 q0 q1 h hf
    (modelComparisonAlong_isQuasiIso M N u hu)).symm

theorem modelDeterminantAlong_comp (u : TwoTermHom dC dD) (v : TwoTermHom dD dE)
    (hu : IsQuasiIso u) (hv : IsQuasiIso v) :
    (modelDeterminantAlong M N p0 p1 q0 q1 u hu).trans
      (modelDeterminantAlong N T q0 q1 s0 s1 v hv) =
        modelDeterminantAlong M T p0 p1 s0 s1 (v.comp u) (hv.comp hu) := by
  obtain ⟨h⟩ := modelComparisonAlong_comp M N T u v
  unfold modelDeterminantAlong
  rw [← twoTermDetTransport_comp p0 p1 q0 q1 s0 s1]
  exact (twoTermDetTransport_homotopy p0 p1 s0 s1 h
    ((modelComparisonAlong_isQuasiIso N T v hv).comp
      (modelComparisonAlong_isQuasiIso M N u hu))
    (modelComparisonAlong_isQuasiIso M T (v.comp u) (hv.comp hu))).symm

theorem modelDeterminantAlong_homotopic {u v : TwoTermHom dC dD}
    (H : TwoTermHomotopy u v) (hu : IsQuasiIso u) (hv : IsQuasiIso v) :
    modelDeterminantAlong M N p0 p1 q0 q1 u hu =
      modelDeterminantAlong M N p0 p1 q0 q1 v hv := by
  obtain ⟨h⟩ := modelComparisonAlong_homotopic M N H
  exact (twoTermDetTransport_homotopy p0 p1 q0 q1 h
    (modelComparisonAlong_isQuasiIso M N u hu)
    (modelComparisonAlong_isQuasiIso M N v hv)).symm

theorem modelDeterminantAlong_id :
    modelDeterminantAlong M M p0 p1 p0 p1 (TwoTermHom.id dC) (isQuasiIso_id dC) =
      LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) := by
  obtain ⟨h⟩ := modelComparisonAlong_id M
  exact (twoTermDetTransport_homotopy p0 p1 p0 p1 h (isQuasiIso_id M.d)
    (modelComparisonAlong_isQuasiIso M M (TwoTermHom.id dC) (isQuasiIso_id dC))).trans
      (twoTermDetTransport_id p0 p1 M.d)

end Along

section Covers

open AlgebraicGeometry CategoryTheory ArithCoh.Curves ArithCoh.SheafCoh

variable {R : Type u} [CommRing R] {K : Type v} [Field K] [Algebra R K]
  [FaithfulSMul R K] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))
  {L : X.Modules} {𝔘 𝔙 : FiniteAffineCover X}
  (τ : 𝔙.ι → 𝔘.ι) (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j))
  (A : LineBundleAtlas L 𝔘) (B : LineBundleAtlas L 𝔙)
  (M : FiniteProjectiveModel R (cechComplexR φ L 𝔘))
  (N : FiniteProjectiveModel R (cechComplexR φ L 𝔙))
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K N.P0) (q1 : IntegralDeterminantData R K N.P1)

/-- The comparison uses the actual restrictions of sections on the indicated
cover refinement, retaining the original cokernels and their torsion. -/
def coverRefinementDeterminant :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  modelDeterminantAlong M N p0 p1 q0 q1 (cechRefineR φ τ hτ)
    (cechRefineR_isQuasiIso φ τ hτ A B)

/-- Every finite-model lift compatible with actual section restriction gives
the same integral line map. -/
theorem coverRefinementDeterminant_unique (f : TwoTermHom M.d N.d) (hf : IsQuasiIso f)
    (H : TwoTermHomotopy (N.toC.comp f) ((cechRefineR φ τ hτ).comp M.toC)) :
    twoTermDetTransport p0 p1 q0 q1 f hf =
      coverRefinementDeterminant φ τ hτ A B M N p0 p1 q0 q1 :=
  modelDeterminantAlong_unique M N p0 p1 q0 q1 (cechRefineR φ τ hτ)
    (cechRefineR_isQuasiIso φ τ hτ A B) f hf H

/-- Actual restrictions of sections compose on both zero cochains and the
unchanged submodule of one-cocycles. -/
theorem cechRefineR_comp_actual {𝔚 : FiniteAffineCover X}
    (σ : 𝔚.ι → 𝔙.ι) (hσ : ∀ j, 𝔚.U j ≤ 𝔙.U (σ j)) :
    (cechRefineR φ σ hσ (L := L)).comp (cechRefineR φ τ hτ) =
      cechRefineR φ (τ ∘ σ) (fun j => (hσ j).trans (hτ (σ j))) := by
  apply TwoTermHom.ext'
  · ext b j
    exact sres_sres (modAb L) (hτ (σ j)) (hσ j) (b (τ (σ j)))
  · apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext j k
    exact sres_sres (modAb L) (inf_le_inf (hτ (σ j)) (hτ (σ k)))
      (inf_le_inf (hσ j) (hσ k)) (c.1 (τ (σ j)) (τ (σ k)))

/-- Two genuine affine-cover refinements induce the composite integral line
comparison, without replacing either restriction map by a cohomology choice. -/
theorem coverRefinementDeterminant_comp {𝔚 : FiniteAffineCover X}
    (σ : 𝔚.ι → 𝔙.ι) (hσ : ∀ j, 𝔚.U j ≤ 𝔙.U (σ j))
    (D : LineBundleAtlas L 𝔚)
    (T : FiniteProjectiveModel R (cechComplexR φ L 𝔚))
    (s0 : IntegralDeterminantData R K T.P0) (s1 : IntegralDeterminantData R K T.P1) :
    (coverRefinementDeterminant φ τ hτ A B M N p0 p1 q0 q1).trans
      (coverRefinementDeterminant φ σ hσ B D N T q0 q1 s0 s1) =
        coverRefinementDeterminant φ (τ ∘ σ) (fun j => (hσ j).trans (hτ (σ j)))
          A D M T p0 p1 s0 s1 := by
  unfold coverRefinementDeterminant
  rw [modelDeterminantAlong_comp M N T p0 p1 q0 q1 s0 s1]
  congr 1
  exact cechRefineR_comp_actual φ τ hτ σ hσ

end Covers
end ArithCoh.SerreLambda
