module

public import RequestProject.Mumford.SurfaceThreeTermComparison
public import RequestProject.Mumford.SurfaceFiniteDeterminantModel

/-! Actual finite determinant models compare over an arbitrary original geometric cochain complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex ZeroObject DerivedCategory

namespace ArithCoh.Mumford.SurfaceGeometricModelComparison
open SurfaceDeterminantInsertion SurfaceFiniteDeterminantModel SurfaceThreeTermComparison
open ArithCoh.SerreLambda

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]
  (M : IntegralSurfaceModel.{0,0,0} R K)

def integralSurfaceZ : CochainComplex (ModuleCat R) ℤ :=
  (integralSurfaceCochain M).extend ComplexShape.embeddingUpNat

theorem integralSurfaceZ_projective (k : ℤ) :
    CategoryTheory.Projective ((integralSurfaceZ M).X k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    apply CategoryTheory.Projective.of_iso
      ((integralSurfaceCochain M).extendXIso ComplexShape.embeddingUpNat (i := q) rfl).symm
    rcases q with _ | _ | _ | q
    · letI := M.projective0
      change CategoryTheory.Projective M.term0
      infer_instance
    · letI := M.projective1
      change CategoryTheory.Projective M.term1
      infer_instance
    · letI := M.projective2
      change CategoryTheory.Projective M.term2
      infer_instance
    · exact (isZero_zero (ModuleCat R)).projective
  · exact ((integralSurfaceCochain M).isZero_extend_X ComplexShape.embeddingUpNat k
      (fun q => by change (q : ℤ) ≠ k; omega)).projective

theorem integralSurfaceZ_isStrictlyLE : (integralSurfaceZ M).IsStrictlyLE (2 : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro k hk
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  apply ((integralSurfaceCochain M).extendXIso ComplexShape.embeddingUpNat (i := q) rfl).isZero_iff.mpr
  rcases q with _ | _ | _ | q
  · omega
  · omega
  · omega
  · exact isZero_zero (ModuleCat R)

theorem integralSurfaceZ_isKProjective : (integralSurfaceZ M).IsKProjective := by
  letI := integralSurfaceZ_isStrictlyLE M
  letI (k : ℤ) := integralSurfaceZ_projective M k
  exact CochainComplex.isKProjective_of_projective (integralSurfaceZ M) 2

variable (N : IntegralSurfaceModel.{0,0,0} R K)
  (T : CochainComplex (ModuleCat R) ℕ)
  (u : integralSurfaceCochain M ⟶ T) (v : integralSurfaceCochain N ⟶ T)
  [QuasiIso u] [QuasiIso v]

/-- The original full geometric target may have terms in every natural degree. -/
theorem exists_geometricComparisonZ :
    ∃ w : integralSurfaceZ M ⟶ integralSurfaceZ N,
      Nonempty (Homotopy (w ≫ extendMap v ComplexShape.embeddingUpNat)
        (extendMap u ComplexShape.embeddingUpNat)) ∧ QuasiIso w := by
  letI := HasDerivedCategory.standard (ModuleCat.{0} R)
  letI := integralSurfaceZ_isKProjective M
  let q := HomotopyCategory.quotient (ModuleCat R) (ComplexShape.up ℤ)
  let uz := extendMap u ComplexShape.embeddingUpNat
  let vz := extendMap v ComplexShape.embeddingUpNat
  have he : Qh.map (q.map vz) =
      (quotientCompQhIso (ModuleCat R)).hom.app (integralSurfaceZ N) ≫ Q.map vz ≫
        (quotientCompQhIso (ModuleCat R)).inv.app (T.extend ComplexShape.embeddingUpNat) := by
    have h := (quotientCompQhIso (ModuleCat R)).hom.naturality vz
    simp only [Functor.comp_map] at h
    dsimp only [integralSurfaceZ]
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  haveI : IsIso (Qh.map (q.map vz)) := by rw [he]; infer_instance
  obtain ⟨w', hw'⟩ := (CochainComplex.IsKProjective.Qh_map_bijective
    (integralSurfaceZ M) (q.obj (integralSurfaceZ N))).surjective
      (Qh.map (q.map uz) ≫ inv (Qh.map (q.map vz)))
  obtain ⟨w, rfl⟩ := q.map_surjective w'
  have ht : Homotopy (w ≫ vz) uz := by
    apply HomotopyCategory.homotopyOfEq
    apply (CochainComplex.IsKProjective.Qh_map_bijective
      (integralSurfaceZ M) (q.obj (T.extend ComplexShape.embeddingUpNat))).injective
    simp only [Functor.map_comp]
    rw [hw', Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  haveI : QuasiIso (w ≫ vz) := by
    rw [quasiIso_iff]
    intro k
    rw [quasiIsoAt_iff_isIso_homologyMap, ht.homologyMap_eq]
    infer_instance
  exact ⟨w, ⟨ht⟩, quasiIso_of_comp_right w vz⟩

include T u v in
/-- The actual determinant models have genuine three-term comparison maps even
when their original common geometric complex is unbounded above as a complex. -/
theorem exists_geometricThreeTermComparison :
    ∃ w : SurfaceFiniteModel.ThreeTermHom M.differential M.differential12
        N.differential N.differential12,
      IsQuasiIso (w.cyclesHom M.square_zero N.square_zero) ∧
        Function.Bijective w.H2map := by
  obtain ⟨w, _, hw⟩ := exists_geometricComparisonZ M N T u v
  let E := ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R)
  let wn : integralSurfaceCochain M ⟶ integralSurfaceCochain N := E.preimage w
  have hw' : QuasiIso (extendMap wn ComplexShape.embeddingUpNat) := by
    change QuasiIso (E.map (E.preimage w))
    rw [Functor.map_preimage]
    exact hw
  letI : QuasiIso wn := (quasiIso_extendMap_iff _ _ _ ComplexShape.embeddingUpNat).mp hw'
  exact ⟨cochainMapToThreeTerm M.square_zero N.square_zero wn,
    cochainMapToThreeTerm_quasiIso M.square_zero N.square_zero wn⟩

end ArithCoh.Mumford.SurfaceGeometricModelComparison
