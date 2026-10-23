module

public import RequestProject.SerreLambda.ExtAtlasEquationFamily
public import RequestProject.SerreLambda.ExtIdealCoefficientRestriction
public import RequestProject.SerreLambda.ExtAffineChartComparison

/-! The existing atlas comparison is the fixed-codimension equation comparison.
The only transport is the recorded equality between the actual equation-list
length and the codimension. In particular all module actions are unchanged. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section Transport
variable {B : Type} [CommRing B]

/-- Moving the degree of the genuine comparison is the same as moving the
finite index of its actual regular equations. -/
theorem equationExtConormalAtIdeal_transport {m n : ℕ} (h : m = n)
    (f : Fin m → B) (hf : RegularEquationFamily m f)
    (I : Ideal B) (hI : familyIdeal f = I) :
    (show idealTopExtModule I n ≃ₗ[B ⧸ I] idealDualConormalModule I n from
      h ▸ equationExtConormalAtIdeal f hf I hI) =
      equationExtConormalAtIdeal (h ▸ f) (by subst n; exact hf) I
        (by subst n; exact hI) := by
  subst n
  rfl

end Transport

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The old chart equivalence uses precisely the fixed-codimension family. -/
theorem atlasChartExtConormalEquiv_eq_fixed (j : A.ι) :
    atlasChartExtConormalEquiv A j =
      equationExtConormalAtIdeal (atlasEquationFamily A j)
        (atlasEquationFamily_regular A j) (A.ideal j)
        (atlasEquationFamily_ideal A j) := by
  exact equationExtConormalAtIdeal_transport (A.length j) (A.equations j).get
    (regularEquationFamily_of_isWeaklyRegular _ (by simpa using A.regular j))
    (A.ideal j) (atlasChartEquationIdeal A j)

/-- The existing module-category chart comparison is the genuine comparison
used in coefficient restriction at the actual geometric ideal. -/
theorem atlasChartExtConormalIso_eq_fixed (j : A.ι) :
    atlasChartExtConormalIso A j =
      equationExtConormalModuleIsoAtIdeal (atlasEquationFamily A j)
        (atlasEquationFamily_regular A j) (A.ideal j)
        (atlasEquationFamily_ideal A j) := by
  unfold atlasChartExtConormalIso equationExtConormalModuleIsoAtIdeal
  rw [atlasChartExtConormalEquiv_eq_fixed]

/-- Tilde and the existing source-chart pullback preserve the same identity. -/
theorem atlasChartExtNormalDetSheafIso_eq_fixed (j : A.ι) :
    atlasChartExtNormalDetSheafIso A j =
      (Scheme.Modules.pullback (A.sourceChartMap j)).mapIso
        (equationExtConormalTildeIsoAtIdeal (atlasEquationFamily A j)
          (atlasEquationFamily_regular A j) (A.ideal j)
          (atlasEquationFamily_ideal A j)) := by
  unfold atlasChartExtNormalDetSheafIso equationExtConormalTildeIsoAtIdeal
  rw [atlasChartExtConormalIso_eq_fixed]

end ArithCoh.SerreLambda
