module

public import RequestProject.SerreLambda.AffineResolutionHomRowMap

/-! The actual homology map of the original Hom-row pullback agrees with
modern Ext precomposition, checked on original cocycles and their canonical
homology projections. This fixes the top-homology square used by Serre. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex Opposite
namespace ArithCoh.SerreLambda
variable {B : Type} [CommRing B] {X Y : ModuleCat B}
  (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  {g : X ⟶ Y} (φ : ProjectiveResolution.Hom P Q g) (W : ModuleCat B)

/-- Pullback takes the original cocycle class to the class of its literal
precomposition by the actual projective-resolution comparison. -/
theorem affineResolutionHomRowMap_class {q : ℕ}
    (y : Q.complex.X q ⟶ W) (hy : Q.complex.d (q + 1) q ≫ y = 0) :
    HomologicalComplex.homologyMap (affineResolutionHomRowMap P Q φ W) q
      (Q.linearYonedaHomologyClass y hy) =
    P.linearYonedaHomologyClass (φ.hom.f q ≫ y)
      (by simp [← φ.hom.comm_assoc, hy]) := by
  let T := Q.complex.linearYonedaObj B W
  let S := P.complex.linearYonedaObj B W
  let u := affineResolutionHomRowMap P Q φ W
  let z := Q.linearYonedaCocycle y hy
  let z' := P.linearYonedaCocycle (φ.hom.f q ≫ y)
    (by simp [← φ.hom.comm_assoc, hy])
  have hc : HomologicalComplex.cyclesMap u q ((T.sc q).moduleCatCyclesIso.inv z) =
      (S.sc q).moduleCatCyclesIso.inv z' := by
    apply (ModuleCat.mono_iff_injective (S.iCycles q)).mp inferInstance
    have hn := congrArg (fun e => e.hom ((T.sc q).moduleCatCyclesIso.inv z))
      (HomologicalComplex.cyclesMap_i u q)
    change (S.iCycles q) (HomologicalComplex.cyclesMap u q ((T.sc q).moduleCatCyclesIso.inv z)) =
      (u.f q) ((T.iCycles q) ((T.sc q).moduleCatCyclesIso.inv z)) at hn
    rw [hn]
    have hT := congrArg (fun e => e.hom z)
      (ShortComplex.moduleCatCyclesIso_inv_iCycles (T.sc q))
    have hS := congrArg (fun e => e.hom z')
      (ShortComplex.moduleCatCyclesIso_inv_iCycles (S.sc q))
    change (T.iCycles q) ((T.sc q).moduleCatCyclesIso.inv z) = y at hT
    change (S.iCycles q) ((S.sc q).moduleCatCyclesIso.inv z') = φ.hom.f q ≫ y at hS
    rw [hT, hS]
    exact affineResolutionHomRowMap_f P Q φ W q y
  rw [Q.linearYonedaHomologyClass_eq y hy, P.linearYonedaHomologyClass_eq]
  change ((T.sc q).moduleCatCyclesIso.inv ≫ T.homologyπ q ≫
    HomologicalComplex.homologyMap u q) z =
      ((S.sc q).moduleCatCyclesIso.inv ≫ S.homologyπ q) z'
  rw [HomologicalComplex.homologyπ_naturality]
  exact congrArg (fun v => (S.homologyπ q) v) hc

/-- Actual Hom-row homology, not an abstract dimension identification,
computes the original Ext pullback under the prescribed resolution adapters. -/
theorem affineResolutionHomRowMap_ext (q : ℕ)
    (z : (Q.complex.linearYonedaObj B W).homology q) :
    P.homologyLinearYonedaEquivExt W q
      (HomologicalComplex.homologyMap (affineResolutionHomRowMap P Q φ W) q z) =
      (Abelian.Ext.mk₀ g).comp (Q.homologyLinearYonedaEquivExt W q z) (zero_add q) := by
  obtain ⟨y, hy, rfl⟩ := Q.linearYonedaHomologyClass_surjective z
  rw [affineResolutionHomRowMap_class, P.homologyLinearYonedaEquivExt_class,
    Q.homologyLinearYonedaEquivExt_class]
  exact (ProjectiveResolution.mk₀_comp_extMk y (q + 1) rfl hy φ).symm

end ArithCoh.SerreLambda
