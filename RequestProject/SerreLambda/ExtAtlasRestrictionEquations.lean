module

public import RequestProject.SerreLambda.ExtAffineChartComparison
public import RequestProject.SerreLambda.ExtEquationLocalizationTop
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! The actual ambient affine restrictions preserve the regular equations
and their actual embedding ideals. Flatness is proved for the coefficient
restriction; it is not an assumption on a coefficient sheaf. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}}

/-- Restriction between two actual affine opens is a flat ring map. -/
theorem affineOpenRestriction_flat {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (Y.presheaf.map (homOfLE h).op).hom.Flat := by
  simpa only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp] using
    (Scheme.Hom.flat_appLE (𝟙 Y) hU hV h)

/-- The genuine embedding kernels commute with actual affine restriction. -/
theorem immersionKernel_map_affineRestriction (i : X ⟶ Y) [IsClosedImmersion i]
    {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (RingHom.ker (i.app U).hom).map (Y.presheaf.map (homOfLE h).op).hom =
      RingHom.ker (i.app V).hom := by
  simpa only [Scheme.Hom.ker_apply] using
    (i.ker.map_ideal (U := ⟨V, hV⟩) (V := ⟨U, hU⟩) h)

/-- The same original equation family remains regular on a smaller affine
open, with no separately supplied regularity premise. -/
theorem affineRestrictedEquations_regular {U V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {n : ℕ} (f : Fin n → Γ(Y, U)) (hf : RegularEquationFamily n f) :
    RegularEquationFamily n ((Y.presheaf.map (homOfLE h).op).hom ∘ f) :=
  equationFamily_regular_of_flat _ (affineOpenRestriction_flat hU hV h) f hf

/-- Restricted regular equations generate the actual smaller embedding
kernel, rather than a separately chosen overlap ideal. -/
theorem affineRestrictedEquations_ideal (i : X ⟶ Y) [IsClosedImmersion i]
    {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    {n : ℕ} (f : Fin n → Γ(Y, U)) (hf : familyIdeal f = RingHom.ker (i.app U).hom) :
    familyIdeal ((Y.presheaf.map (homOfLE h).op).hom ∘ f) =
      RingHom.ker (i.app V).hom := by
  rw [familyIdeal, Set.range_comp, ← Ideal.map_span, ← familyIdeal, hf]
  exact immersionKernel_map_affineRestriction i hU hV h

variable {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The literal equation list of an atlas chart restricted to an actual
common affine subopen. -/
def atlasRestrictedEquations (j : A.ι) {V : Y.Opens} (h : V ≤ A.U j) :
    Fin (A.equations j).length → Γ(Y, V) :=
  (Y.presheaf.map (homOfLE h).op).hom ∘ (A.equations j).get

/-- Actual atlas equations retain their regularity on the common affine open. -/
theorem atlasRestrictedEquations_regular (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    RegularEquationFamily (A.equations j).length (atlasRestrictedEquations A j h) :=
  affineRestrictedEquations_regular (A.affine j) hV h (A.equations j).get
    (regularEquationFamily_of_isWeaklyRegular _ (by simpa using A.regular j))

/-- Actual atlas equations restrict to exactly the actual overlap kernel. -/
theorem atlasRestrictedEquations_ideal (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    familyIdeal (atlasRestrictedEquations A j h) = RingHom.ker (i.app V).hom :=
  affineRestrictedEquations_ideal i (A.affine j) hV h (A.equations j).get
    (atlasChartEquationIdeal A j)

end ArithCoh.SerreLambda
