module

public import RequestProject.RelativeCanonical.DeterminantCocycleCore
public import RequestProject.RelativeCanonical.ConormalExteriorFramesCore
public import RequestProject.Archimedean.TopExteriorBasisNaturality
public import RequestProject.Archimedean.ChartCoordinateSheafification
public import RequestProject.Reuse.AnthropicModuleExteriorPower

@[expose] public section

/-!
# Intrinsic determinant comparison from the existing generic proof bodies

Extracted from RequestProject/RelativeCanonical/OriginalConormalIntrinsicExterior.lean
at DRR 0d892b5fe25e8735a524ed5e25e79c2666db05b1,
Git blob bfb9162646b4283cec5ca32cb84f9f0166e54b14.
The generic declarations are reused verbatim. The arithmetic conormal import
and final arithmetic specialization are omitted. This is an extracted owner,
not an unchanged donor. Its compiler/audit status is recorded separately.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.OriginalConormal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The normalized determinant coordinate of a genuine finite basis
is exactly the normalized universal top-exterior coordinate from the
independent alternating-multilinear construction. -/
theorem determinantFrame_eq_topExteriorBasisCoordinate {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    determinantFrame b = ArithCoh.Archimedean.topExteriorBasisCoordinate b := by
  apply LinearEquiv.ext
  intro x
  let e := ArithCoh.Archimedean.topExteriorBasisCoordinate b
  have hx : x = (e x) • exteriorPower.ιMulti R n b := by
    calc
      x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ = (e x) • e.symm 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      _ = _ := by rw [ArithCoh.Archimedean.topExteriorBasisCoordinate_symm_one]
  rw [hx, map_smul, map_smul,
    determinantFrame_ιMulti_self,
    ArithCoh.Archimedean.topExteriorBasisCoordinate_wedge]

variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ}
  {ι : Type} (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)

/-- Actual restriction of the ordered basis supplied by the ORIGINAL
module-sheaf free frame. Both sides are literal underlying
sections of the same original sheaf. -/
theorem sectionFrameBasis_restrict (i : ι)
    {W V : X.Opens} (hi : W ≤ U i) (hVW : V ≤ W) (j : Fin n) :
    F.presheaf.map (homOfLE hVW).op
        (sectionFrameBasis U A i W hi j) =
      sectionFrameBasis U A i V (hVW.trans hi) j := by
  simp only [sectionFrameBasis, Module.Basis.coe_ofEquivFun]
  rw [(A i).symm_res hi hVW]
  congr 1
  funext k
  by_cases hk : j = k <;> simp [Pi.single_apply, hk]

/-- The determinant coordinates of the original conormal sheaf commute
with every genuine open restriction, not only standard affine charts.
This is the normalization needed for a CANONICAL global sheaf map. -/
theorem conormalExteriorFrame_coordinate_restrict (i : ι)
    {W V : X.Opens} (hi : W ≤ U i) (hVW : V ≤ W)
    (x : ExteriorAlgebra.exteriorPower Γ(X, W) n Γ(F, W)) :
    determinantFrame (sectionFrameBasis U A i V (hVW.trans hi))
        ((PresheafOfModules.exteriorPower n F.val).map
          (homOfLE hVW).op x) =
      resO hVW (determinantFrame (sectionFrameBasis U A i W hi) x) := by
  rw [determinantFrame_eq_topExteriorBasisCoordinate,
    determinantFrame_eq_topExteriorBasisCoordinate]
  exact ArithCoh.Archimedean.topExteriorBasisCoordinate_naturality
    X.presheaf F.val n (homOfLE hVW).op
      (sectionFrameBasis U A i W hi)
      (sectionFrameBasis U A i V (hVW.trans hi))
      (sectionFrameBasis_restrict U A i hi hVW) x

/-- The ORIGINAL top-exterior coordinate changes by exactly the
existing DETERMINANT cocycle, on every actual common open.
There is no independent cocycle or guessed change of equation sign. -/
theorem conormalExteriorFrame_coordinate_cocycle (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j)
    (x : ExteriorAlgebra.exteriorPower Γ(X, W) n Γ(F, W)) :
    determinantFrame (sectionFrameBasis U A i W hi) x =
      resO (le_inf hi hj) ((determinantCocycle U A).transition i j) *
        determinantFrame (sectionFrameBasis U A j W hj) x := by
  calc
    _ = (frameTransitionMatrix U A i j W hi hj).det *
          determinantFrame (sectionFrameBasis U A j W hj) x :=
      conormalExteriorFrame_transition U A i j W hi hj x
    _ = _ := by
      have ht := frameTransitionDet_res U A i j (U i ⊓ U j) W
        inf_le_left inf_le_right (le_inf hi hj)
      change resO (le_inf hi hj)
        ((determinantCocycle U A).transition i j) =
          (frameTransitionMatrix U A i j W hi hj).det at ht
      rw [ht]

/-- True canonical sheafification of the ORIGINAL conormal top wedge.
The codomain is the EXISTING globally glued determinant line whose
transitions come from the same original free sheaf. -/
noncomputable def determinantLineIntrinsicExteriorIso
    (hU : (⨆ i, U i) = ⊤) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
      ((Scheme.Modules.presheafExteriorPower X n).obj F.val) ≅
      determinantLine U A := by
  apply chartCoordinateSheafificationIso U (determinantCocycle U A)
    ((Scheme.Modules.presheafExteriorPower X n).obj F.val)
    (fun i W hi => determinantFrame (sectionFrameBasis U A i W hi))
  · intro i W V hi hVW x
    exact conormalExteriorFrame_coordinate_restrict U A i hi hVW x
  · intro i j W hi hj x
    exact conormalExteriorFrame_coordinate_cocycle U A i j W hi hj x
  · intro x
    have hx : x ∈ ⨆ i, U i := by rw [hU]; trivial
    exact Opens.mem_iSup.mp hx

/-- The genuine determinant lines of two unrelated original free-frame
atlases of the SAME sheaf are canonically identified through the actual
intrinsic exterior-power sheaf. No matrix-choice comparison assumption. -/
noncomputable def determinantLineChangeAtlas
    {κ : Type} (V : κ → X.Opens)
    (B : ∀ j, ModuleRankFrameOn F (V j) n)
    (hU : (⨆ i, U i) = ⊤) (hV : (⨆ j, V j) = ⊤) :
    determinantLine U A ≅ determinantLine V B :=
  (determinantLineIntrinsicExteriorIso U A hU).symm ≪≫
    determinantLineIntrinsicExteriorIso V B hV

end ArithCoh.Mumford.OriginalConormal
