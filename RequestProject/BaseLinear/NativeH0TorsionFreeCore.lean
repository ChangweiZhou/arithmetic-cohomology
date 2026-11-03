module

public import RequestProject.BaseLinear.FlatSectionRingCore
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
public import RequestProject.DRR.Divisor.H0LinearSectionsCore
public import RequestProject.RelativeCanonical.LocalLineFramesCore

/-! The actual native degree-zero cohomology embeds in its affine frame coordinates.
Flatness of the actual structure map then gives torsion-freeness over a Dedekind base. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.DRR.Divisor ArithCoh.ClosedImmersion
  ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Curves

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  (φ : R →+* Γ(X, ⊤)) (L : X.Modules) (𝔘 : FiniteAffineCover X)
  (A : LineBundleAtlas L 𝔘)

/-- The literal native H0 section, restricted and evaluated in each actual affine frame. -/
def nativeH0FrameCoordinates : HR φ L 0 →ₗ[R] (∀ i, ΓR φ (𝔘.U i)) where
  toFun x i := (A i).e (𝔘.U i) le_rfl
    (L.presheaf.map (homOfLE (𝔘.le_top' i)).op (H0Sec φ L x))
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply]
  map_smul' r x := by
    funext i
    change (A i).e (𝔘.U i) le_rfl
      (L.presheaf.map (homOfLE (𝔘.le_top' i)).op (H0Sec φ L (r • x))) =
      baseSec φ (𝔘.U i) r * (A i).e (𝔘.U i) le_rfl
        (L.presheaf.map (homOfLE (𝔘.le_top' i)).op (H0Sec φ L x))
    rw [H0Sec_smul, Scheme.Modules.map_smul, resO_map, resO_baseSec,
      LinearEquiv.map_smul, smul_eq_mul]

/-- Equality in the actual local coordinates implies equality of native H0 classes. -/
theorem nativeH0FrameCoordinates_injective :
    Function.Injective (nativeH0FrameCoordinates φ L 𝔘 A) := by
  intro x y h
  apply (H0Sec φ L).injective
  refine TopCat.Sheaf.eq_of_locally_eq' (modAb L) 𝔘.U ⊤
    (fun i => homOfLE (𝔘.le_top' i)) 𝔘.top_le _ _ ?_
  intro i
  apply ((A i).e (𝔘.U i) le_rfl).injective
  exact congrFun h i

include 𝔘 A in
/-- Actual affine frames and a flat structure map force native H0 to be torsion-free. -/
theorem nativeH0_isTorsionFree_of_flat [IsDedekindDomain R]
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f] :
    Module.IsTorsionFree R (HR (baseHom f) L 0) := by
  letI (i : 𝔘.ι) : Module.IsTorsionFree R (ΓR (baseHom f) (𝔘.U i)) :=
    isTorsionFree_ΓR_of_flat f (𝔘.isAffine i)
  exact ArithCoh.isTorsionFree_of_injective
    (nativeH0FrameCoordinates (baseHom f) L 𝔘 A)
    (nativeH0FrameCoordinates_injective (baseHom f) L 𝔘 A)

/-- For a genuinely locally rank-one line, the required affine atlas is constructed. -/
theorem nativeH0_isTorsionFree_of_locallyRankOne [IsDedekindDomain R] [CompactSpace X]
    (f : X ⟶ Spec (CommRingCat.of R)) [Flat f]
    (hL : LocallyRankOne L) : Module.IsTorsionFree R (HR (baseHom f) L 0) := by
  obtain ⟨𝔙, ⟨B⟩⟩ := exists_finiteAffineAtlas L (localFrames_of_locallyRankOne L hL)
  exact nativeH0_isTorsionFree_of_flat L 𝔙 B f

end ArithCoh.Curves
