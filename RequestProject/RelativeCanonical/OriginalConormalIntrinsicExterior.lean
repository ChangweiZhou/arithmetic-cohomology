module

public import RequestProject.RelativeCanonical.OriginalArithmeticConormalDeterminantLines
public import RequestProject.RelativeCanonical.ConormalExteriorFramesCore
public import RequestProject.Archimedean.TopExteriorBasisNaturality
public import RequestProject.Archimedean.ChartCoordinateSheafification
public import RequestProject.Reuse.AnthropicModuleExteriorPower

@[expose] public section

/-!
# The global conormal determinant is the intrinsic top exterior sheaf

The original closed immersion already supplies the genuine conormal
O_X-module sheaf and the equation-normalized regular-immersion atlas.
Its global determinant line was constructed by gluing determinants of
the ACTUAL conormal sheaf frame-change matrices.

This file constructs the missing identification of that glued line with
the sheafification of the ACTUAL presheaf top exterior power of the
ORIGINAL conormal sheaf. On each real chart, the comparison is the
normalized determinant coordinate of the original frame, and the
transition proof is the already proved geometric exterior-power
frame-change formula. The restriction proof uses the real module-sheaf
frame's naturality. No auxiliary equation scalar is supplied.

The generic theorem also compares two completely different framed
atlases for the SAME original module sheaf through its intrinsic top
exterior sheaf. That eliminates the chart-choice ambiguity of the
conormal determinant of the original LCI arithmetic curve.

This is a genuine SHEAF isomorphism candidate, not just equality of
Picard classes. Its source is intrinsic to the SPECIFIED conormal
sheaf; this does NOT yet compare different closed embeddings, produce
the original geometric dualizing sheaf, or construct a Mumford section.

UNCOMPILED integration candidate. The original incoming proof bodies are
reused against the checked actual arithmetic conormal frame and determinant
construction. The namespace and direct imports are adapted; no additional
comparison or normalization hypothesis is supplied.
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

/-- Concrete specialization: the global determinant line of the
ACTUAL arithmetic curve's conormal immersion sheaf is intrinsically
the top exterior sheaf, with the original geometric equations
providing its normalized chart coordinates. -/
noncomputable def arithmeticConormalIntrinsicExteriorIso
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) :
    (PresheafOfModules.sheafification (𝟙 C.X.ringCatSheaf.val)).obj
      ((Scheme.Modules.presheafExteriorPower C.X C.codimension).obj
        (immersionConormalSheaf C.embedding).val) ≅
      arithmeticConormalDeterminant C :=
  determinantLineIntrinsicExteriorIso
    (conormalCover C) (conormalCoordinates C) C.regularImmersion.cover

end ArithCoh.Mumford.OriginalConormal
