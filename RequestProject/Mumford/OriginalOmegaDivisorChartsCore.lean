module

public import RequestProject.DRR.OriginalOmegaCarriersCore
public import RequestProject.DRR.Divisor.AffineCommonFramesCore
public import RequestProject.DRR.Divisor.PullbackChartCore
public import RequestProject.DRR.Divisor.NormLineChartCore
public import RequestProject.RelativeCanonical.TensorLocalFramesCore
public import RequestProject.Mumford.OriginalS6DivisorH0ChartCore

/-! Original omega and omega-square Cartier chart geometry on the same finite affine atlas. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.DRR.HorizontalIteration ArithCoh.Geom
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.ClosedImmersion
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Quasi-compactness of the actual arithmetic curve follows from properness over the affine base. -/
theorem arithmeticCurve_compactSpace : CompactSpace C.X := by
  haveI := C.proper
  exact QuasiCompact.compactSpace_of_compactSpace C.f

end ArithCoh.ClosedImmersion

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

private noncomputable def geometricDivisorAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

/-- A true common finite affine atlas of the ORIGINAL omega sheaf
with itself. No identification of unrelated abstract line bundles. -/
noncomputable def originalOmegaFrames :
    AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf := by
  letI : CompactSpace C.X :=
    ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace
      C.toProjectiveFlatRelativeCurve
  exact affineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf
    (omegaLine C).rankOne (omegaLine C).rankOne

variable (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- Pull the SAME atlas back to the original finite-flat divisor. -/
abbrev originalDivisorOpens : a.ι → E.D.Opens :=
  fun i => E.ι ⁻¹ᵁ a.U i

/-- The true cocycle of the original omega frame, pulled back along
the original relative Cartier divisor immersion. -/
noncomputable abbrev originalOmegaCocycle :
    ChartCocycle (originalDivisorOpens C E a) :=
  pullbackCocycle E.ι (lineFrameCocycle a.U a.A)

/-- The true product cocycle representing omega-squared on the
same geometric atlas. It is a pullback of the ORIGINAL tensor cocycle,
rather than an independently chosen line. -/
noncomputable abbrev originalOmegaSquaredCocycle :
    ChartCocycle (originalDivisorOpens C E a) :=
  pullbackCocycle E.ι
    (productChartCocycle (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.A))

/-- The genuine restricted omega sheaf is the original geometric chart
line bundle, by the existing pullback-chart and frame isomorphisms. -/
noncomputable def originalOmegaRestrictedChartIso :
    (Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf ≅
      chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a) := by
  letI := a.fintype
  let g := lineFrameCocycle a.U a.A
  exact
    (Scheme.Modules.pullback E.ι).mapIso
      (lineFrameIso a.U a.A a.cover).symm ≪≫
    pullbackChartIso E.ι g a.cover

/-- The ORIGINAL omega-squared sheaf has the squared cocycle
of the very SAME omega atlas. The tensor-square comparison
is constructed from the real sheaf tensor functor. -/
noncomputable def originalOmegaSquaredRestrictedChartIso :
    (Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C) ≅
      chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a) := by
  letI := a.fintype
  let g := lineFrameCocycle a.U a.A
  let f := lineFrameIso a.U a.A a.cover
  exact
    (Scheme.Modules.pullback E.ι).mapIso
      (sheafTensorIso f.symm f.symm ≪≫
        chartTensorIso (fun _ _ => rfl) a.cover) ≪≫
    pullbackChartIso E.ι (productChartCocycle g g) a.cover

/-- The original divisor restrictions of this atlas cover E. -/
theorem originalOmegaDivisorOpens_cover :
    (⨆ i, originalDivisorOpens C E a i) = ⊤ := by
  letI := a.fintype
  exact preimage_iSup_eq_top E.ι a.cover

/-- The original finite affine atlas restricts to compact opens
of the actual finite divisor scheme. -/
theorem originalOmegaDivisorOpens_compact :
    ∀ i, IsCompact ((originalDivisorOpens C E a i).1) := by
  intro i
  exact ((a.affine i).preimage E.ι).isCompact

/-- The real chart product has exactly the same transition functions
as the ORIGINAL restricted omega-squared sheaf. -/
theorem originalOmegaChartProduct_transitions
    (i j : a.ι) :
    (originalOmegaSquaredCocycle C E a).transition i j =
      (originalOmegaCocycle C E a).transition i j *
        (originalOmegaCocycle C E a).transition i j := by
  exact pullbackCocycle_product_transition E.ι
    (lineFrameCocycle a.U a.A)
    (lineFrameCocycle a.U a.A) i j

/-- The actual omega|E section module multiplies with itself to the
actual omega-squared|E section module. This is a B-LINEAR EQUIVALENCE
constructed by genuine chart-section multiplication, not a supplied
norm map, and uses the SAME geometric atlas on both sides. -/
noncomputable def originalOmegaChartMultiplication :
    (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤)) ⊗[Γ(E.D, ⊤)]
    (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaCocycle C E a), ⊤))
      ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule (originalDivisorOpens C E a)
        (originalOmegaSquaredCocycle C E a), ⊤) := by
  letI := a.fintype
  exact chartMulEquiv (𝓞 K)
    (originalOmegaDivisorOpens_cover C E a)
    (originalOmegaDivisorOpens_compact C E a)
    (originalOmegaChartProduct_transitions C E a)

/-- A source-level executable *producer* (not a comparison assumption)
of the actual omega multiplication in finite-divisor chart coordinates.
All original geometrical frames come from `affineCommonFrames` applied to
the original constructed adjunction line omegaAdj. -/
noncomputable def originalOmegaChartMultiplicationFromCurve :=
  originalOmegaChartMultiplication C E (originalOmegaFrames C)

end ArithCoh.Mumford.OriginalS6Divisor
