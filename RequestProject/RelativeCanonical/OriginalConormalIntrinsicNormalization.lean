import RequestProject.RelativeCanonical.OriginalConormalIntrinsicExterior
import RequestProject.Archimedean.ChartCoordinateSheafificationSection

/-!
# Geometric normalization of the intrinsic conormal determinant isomorphism

The previous intrinsic top-wedge/sheaf comparison is not an arbitrary
line isomorphism: it comes from the actual local determinantFrame
coordinates of the original conormal sheaf.

Here the unit of the genuine module-sheafification adjunction is
evaluated on EVERY original top-exterior section. The resulting
original global determinant-line section has EXACTLY its original
basis determinant as the local chart coefficient. In particular,
the ordered wedge of the actual conormal equations maps to coefficient
one, with NO unknown invertible scalar.

This is stronger than an isomorphism of Picard classes and is the
correct normalization needed before the dual normal determinant is
used in the eventual integral dualizing-line adjunction.

Integration over the actual arithmetic conormal assembly. No extra
normalization premise is introduced.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical

namespace ArithCoh.Mumford.OriginalConormal

variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ}
  {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleRankFrameOn F (U i) n)
  (hU : (⨆ i, U i) = ⊤)

/-- The intrinsic-to-glued comparison sends EVERY original exterior
section, via the ORIGINAL sheafification unit, to its literal
original determinant coordinate. No re-normalized local frame
or independently selected determinant character is used. -/
theorem determinantLineIntrinsicExteriorIso_unit_coordinate
    (i : ι) {W : X.Opens} (hi : W ≤ U i)
    (x : ExteriorAlgebra.exteriorPower Γ(X, W) n Γ(F, W)) :
    chartSections (determinantCocycle U A) i hi
      ((determinantLineIntrinsicExteriorIso U A hU).hom.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.val)).unit.app
          ((Scheme.Modules.presheafExteriorPower X n).obj F.val)).app (op W) x)) =
      determinantFrame (sectionFrameBasis U A i W hi) x := by
  let P : X.PresheafOfModules :=
    (Scheme.Modules.presheafExteriorPower X n).obj F.val
  let e : ∀ j (V : X.Opens), V ≤ U j →
      P.obj (op V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
    fun j V hV => determinantFrame (sectionFrameBasis U A j V hV)
  have he : ∀ j {V V' : X.Opens} (hj : V ≤ U j) (h : V' ≤ V)
      (z : P.obj (op V)),
      e j V' (h.trans hj) (modulePresheafRes P h z) =
        resO h (e j V hj z) := by
    intro j V V' hj h z
    exact conormalExteriorFrame_coordinate_restrict U A j hj h z
  have hg : ∀ j k (V : X.Opens) (hj : V ≤ U j) (hk : V ≤ U k)
      (z : P.obj (op V)),
      e j V hj z =
        resO (le_inf hj hk) ((determinantCocycle U A).transition j k) *
          e k V hk z := by
    intro j k V hj hk z
    exact conormalExteriorFrame_coordinate_cocycle U A j k V hj hk z
  have hcover : ∀ y : X, ∃ j, y ∈ U j := by
    intro y
    have hy : y ∈ ⨆ j, U j := by rw [hU]; trivial
    exact Opens.mem_iSup.mp hy
  have h := chartCoordinateSheafificationIso_unit_apply U
    (determinantCocycle U A) P e he hg hcover W x
  have hc := congrArg (chartSections (determinantCocycle U A) i hi) h
  rw [chartCoordinateComparison_chart U
    (determinantCocycle U A) P e he hg i hi] at hc
  change chartSections (determinantCocycle U A) i hi
      ((determinantLineIntrinsicExteriorIso U A hU).hom.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.val)).unit.app P).app (op W) x)) =
      e i W hi x at hc
  exact hc

/-- On the ACTUAL oriented conormal-equation wedge, the coefficient
of the intrinsic global determinant is literally ONE on the original
chart. This pins down the finite-prime unit normalization required
by integral adjunction. -/
theorem determinantLineIntrinsicExteriorIso_generator_one
    (i : ι) {W : X.Opens} (hi : W ≤ U i) :
    chartSections (determinantCocycle U A) i hi
      ((determinantLineIntrinsicExteriorIso U A hU).hom.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 X.ringCatSheaf.val)).unit.app
          ((Scheme.Modules.presheafExteriorPower X n).obj F.val)).app (op W)
            (exteriorPower.ιMulti Γ(X, W) n
              (sectionFrameBasis U A i W hi)))) = 1 := by
  rw [determinantLineIntrinsicExteriorIso_unit_coordinate U A hU i hi]
  exact determinantFrame_ιMulti_self (sectionFrameBasis U A i W hi)

/-- The actual arithmetic intrinsic comparison sends the original frame wedge
through the genuine sheafification unit to coefficient one. -/
theorem arithmeticConormalIntrinsicExteriorIso_generator_one
    {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (i : C.regularImmersion.ι)
    {W : C.X.Opens} (hi : W ≤ conormalCover C i) :
    chartSections (determinantCocycle (conormalCover C) (conormalCoordinates C)) i hi
      ((arithmeticConormalIntrinsicExteriorIso C).hom.val.app (op W)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 C.X.ringCatSheaf.val)).unit.app
          ((Scheme.Modules.presheafExteriorPower C.X C.codimension).obj
            (immersionConormalSheaf C.embedding).val)).app (op W)
          (exteriorPower.ιMulti Γ(C.X, W) C.codimension
            (sectionFrameBasis (conormalCover C) (conormalCoordinates C) i W hi)))) = 1 :=
  determinantLineIntrinsicExteriorIso_generator_one
    (conormalCover C) (conormalCoordinates C) C.regularImmersion.cover i hi

end ArithCoh.Mumford.OriginalConormal
