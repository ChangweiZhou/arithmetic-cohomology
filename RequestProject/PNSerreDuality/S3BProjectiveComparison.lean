module

public import RequestProject.PNSerreDuality.S3BCycleCorrection
public import RequestProject.PNSerreDuality.S3BKProjective
public import RequestProject.PNSerreDuality.KProjectiveDual
public import RequestProject.BaseLinear.ProjectiveModel
public import RequestProject.SerreLambda.TwoTermCochainMaps

/-! Comparing a finite projective model and the actual S3B total over the same
literal Cech realization. The finite-model map is supplied here; the arithmetic
specialization constructs that map from the genuine common Cech truncation. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SerreLambda DerivedCategory

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1}

/-- The actual S4 finite projective model, extended by zero to integer degrees. -/
def finiteProjectiveModelComplex (M : FiniteProjectiveModel R δ) :
    CochainComplex (ModuleCat R) ℤ :=
  (twoTermCochain M.d).extend ComplexShape.embeddingUpNat

theorem finiteProjectiveModelComplex_projective (M : FiniteProjectiveModel R δ) (k : ℤ) :
    CategoryTheory.Projective ((finiteProjectiveModelComplex M).X k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    apply CategoryTheory.Projective.of_iso
      ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := q) rfl).symm
    rcases q with _ | _ | q
    · change CategoryTheory.Projective (ModuleCat.of R M.P0)
      infer_instance
    · change CategoryTheory.Projective (ModuleCat.of R M.P1)
      infer_instance
    · change CategoryTheory.Projective (0 : ModuleCat R)
      infer_instance
  · exact ((twoTermCochain M.d).isZero_extend_X ComplexShape.embeddingUpNat k
      (fun q => by change (q : ℤ) ≠ k; omega)).projective

theorem finiteProjectiveModelComplex_isStrictlyLE (M : FiniteProjectiveModel R δ) :
    (finiteProjectiveModelComplex M).IsStrictlyLE (1 : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  apply ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat (i := q) rfl).isZero_iff.mpr
  rcases q with _ | _ | q
  · omega
  · omega
  · exact isZero_zero (ModuleCat R)

theorem finiteProjectiveModelComplex_isKProjective (M : FiniteProjectiveModel R δ) :
    (finiteProjectiveModelComplex M).IsKProjective := by
  letI := finiteProjectiveModelComplex_isStrictlyLE M
  letI (k : ℤ) := finiteProjectiveModelComplex_projective M k
  exact CochainComplex.isKProjective_of_projective (finiteProjectiveModelComplex M) 1

variable (R) (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- An actual finite projective model map to the same Cech target lifts through
the proved S3B augmentation up to a genuine chain homotopy. Both projective
models, rather than the Cech target, supply the hypotheses for dualizing. -/
theorem exists_finiteProjectiveModel_s3b_comparison
    (M : FiniteProjectiveModel R δ)
    (u : finiteProjectiveModelComplex M ⟶
      sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N))
    (hu : QuasiIso u) :
    ∃ v : finiteProjectiveModelComplex M ⟶ s3bTotalCech R N F hN,
      Nonempty (Homotopy (v ≫ s3bAugmentation R N F hN) u) ∧
        QuasiIso v ∧ QuasiIso (dualCxMap (N := (N : ℤ)) v) := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  letI := finiteProjectiveModelComplex_isKProjective M
  letI := s3bTotalCech_isKProjective R N F hN
  letI := s3bAugmentation_quasiIso R N F hN
  letI := hu
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let qe := q.map (s3bAugmentation R N F hN)
  have hnat : Qh.map qe =
      (quotientCompQhIso (ModuleCat R)).hom.app (s3bTotalCech R N F hN) ≫
        Q.map (s3bAugmentation R N F hN) ≫
          (quotientCompQhIso (ModuleCat R)).inv.app
            (sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)) := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality
      (s3bAugmentation R N F hN)
    simp only [Functor.comp_map] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map qe) := by
    rw [hnat]
    infer_instance
  obtain ⟨v', hv'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective
    (finiteProjectiveModelComplex M) (q.obj (s3bTotalCech R N F hN))).2
      (Qh.map (q.map u) ≫ inv (Qh.map qe))
  obtain ⟨v, rfl⟩ := q.map_surjective v'
  have hv : Qh.map (q.map v) = Qh.map (q.map u) ≫ inv (Qh.map qe) := hv'
  have htriangle : Homotopy (v ≫ s3bAugmentation R N F hN) u := by
    apply HomotopyCategory.homotopyOfEq
    apply (CochainComplex.IsKProjective.Qh_map_bijective (finiteProjectiveModelComplex M)
      (q.obj (sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)))).1
    simp only [Functor.map_comp]
    change Qh.map (q.map v) ≫ Qh.map qe = Qh.map (q.map u)
    rw [hv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  haveI : QuasiIso (v ≫ s3bAugmentation R N F hN) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap, htriangle.homologyMap_eq]
    infer_instance
  haveI : QuasiIso v := quasiIso_of_comp_right v (s3bAugmentation R N F hN)
  exact ⟨v, ⟨htriangle⟩, inferInstance, dualCxMap_quasiIso v N⟩

end ArithCoh.PNSerre
