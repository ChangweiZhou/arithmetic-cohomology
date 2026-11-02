module

public import RequestProject.SerreLambda.ExtConormalOverlap
public import RequestProject.RelativeCanonical.ChartAdjunction

/-! The checked local Ext comparison on the actual regular-immersion charts.
The source is the genuine categorical Ext over each ambient affine coordinate
ring, with its descended quotient action. Tilde and the existing source-chart
map turn the module comparison into an actual sheaf isomorphism on the chart.
Global gluing is a separate compatibility step. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
  (A : RegularImmersionAtlas i c)

/-- Genuine top Ext of the actual ambient chart quotient, with the proved
quotient action rather than a scalar structure transported from a frame. -/
def atlasChartTopExt (j : A.ι) : ModuleCat.{0} (A.quotientRing j) := by
  let B := Γ(Y, A.U j)
  let I := A.ideal j
  letI := quotientExtModule I (ModuleCat.of B B) c
  exact ModuleCat.of (B ⧸ I) (Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) c)

/-- The actual finite equation family has the actual embedding kernel ideal. -/
theorem atlasChartEquationIdeal (j : A.ι) :
    familyIdeal (A.equations j).get = A.ideal j := by
  rw [familyIdeal, ← ofList_ofFn_ideal, List.ofFn_get]
  exact A.generates j

/-- The quotient-linear comparison lands in the existing actual normal
conormal determinant module of this same chart. -/
def atlasChartExtConormalEquiv (j : A.ι) :
    atlasChartTopExt A j ≃ₗ[A.quotientRing j] A.normalDetModule j := by
  have hf : RegularEquationFamily (A.equations j).length (A.equations j).get :=
    regularEquationFamily_of_isWeaklyRegular _ (by simpa using A.regular j)
  let T (d : ℕ) : Type :=
    letI := quotientExtModule (A.ideal j) (ModuleCat.of Γ(Y, A.U j) Γ(Y, A.U j)) d
    Ext (ModuleCat.of Γ(Y, A.U j) (Γ(Y, A.U j) ⧸ A.ideal j))
      (ModuleCat.of Γ(Y, A.U j) Γ(Y, A.U j)) d ≃ₗ[Γ(Y, A.U j) ⧸ A.ideal j]
        Module.Dual (Γ(Y, A.U j) ⧸ A.ideal j)
          (⋀[Γ(Y, A.U j) ⧸ A.ideal j]^d (A.ideal j).Cotangent)
  have e : T (A.equations j).length :=
    equationExtConormalAtIdeal (A.equations j).get hf (A.ideal j)
      (atlasChartEquationIdeal A j)
  exact (show T c from (A.length j) ▸ e)

/-- The same actual chart comparison in ModuleCat. -/
def atlasChartExtConormalIso (j : A.ι) :
    atlasChartTopExt A j ≅ A.normalDetModule j :=
  (atlasChartExtConormalEquiv A j).toModuleIso

/-- The actual affine module sheaf associated to the chart Ext group and
transported to the actual source open by the existing sourceChartMap. -/
def atlasChartExtSheaf (j : A.ι) : (i ⁻¹ᵁ A.U j).toScheme.Modules :=
  (Scheme.Modules.pullback (A.sourceChartMap j)).obj (tilde (atlasChartTopExt A j))

/-- An actual sheaf isomorphism on the source chart, induced from the proved
Ext/conormal comparison through the existing tilde and pullback functors. -/
def atlasChartExtNormalDetSheafIso (j : A.ι) :
    atlasChartExtSheaf A j ≅ A.normalDetSheaf j :=
  (Scheme.Modules.pullback (A.sourceChartMap j)).mapIso
    ((tilde.functor (A.quotientRing j)).mapIso (atlasChartExtConormalIso A j))

/-- The local Ext sheaf is a line, as a consequence of its actual comparison. -/
def atlasChartExtSheafFrame (j : A.ι) :
    atlasChartExtSheaf A j ≅ SheafOfModules.unit (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf :=
  atlasChartExtNormalDetSheafIso A j ≪≫ A.normalDetSheafFrame j

end ArithCoh.SerreLambda
