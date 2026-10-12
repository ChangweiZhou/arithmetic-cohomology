module

public import RequestProject.Mumford.OriginalS6DivisorSectionCoordinates

/-!
# Original canonical divisor quotient: actual omega / omega-squared chart norm input

The original S6 Mumford canonical-divisor construction has two integral
quotient determinant lattices:

  Q1 = det H0(E, omega|E),
  Q2 = det H0(E, (omega tensor omega)|E).

The original finite-divisor norm machinery already multiplies genuine
chart sections. This module constructs the SAME chart sections from one
finite affine frame atlas of the original geometric sheaf omega on C.X.

1. The first chart is the actual pullback of omega|E.
2. The second chart is the actual pullback of omega-squared|E, using
   the SAME frame atlas twice (not an unrelated tensor presentation).
3. The product cocycle and its transition identity yield a genuine
   B-linear product-section equivalence P tensor_B P = T.
4. S6 `IntegralDeterminantData` is pulled back through the TWO
   original geometric sheaf and H0 equivalences, retaining precisely
   the original Q1 and Q2 integral lattices, including the S6 model
   conventions.

There is NO supplied norm map, generic Mumford isomorphism, or Picard
equality. The only auxiliary parameter in the lower-level construction
is a finite geometric frame atlas; an explicit producer constructs such
an atlas from the original proper curve.

The remaining genuinely difficult arrow is to compare the *global*
projective S6 determinant ideal lattices with the local top exterior
determinant norm square and descend the local equivalences, proving
independence of the atlas and the appropriate graded signs.

SOURCE-ONLY, NO Lean compilation or CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

private noncomputable def geometricDivisorAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  geometricDivisorAlgebra C E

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
private abbrev originalDivisorOpens : a.ι → E.D.Opens :=
  fun i => E.ι ⁻¹ᵁ a.U i

/-- The true cocycle of the original omega frame, pulled back along
the original relative Cartier divisor immersion. -/
private noncomputable abbrev originalOmegaCocycle :
    ChartCocycle (originalDivisorOpens C E a) :=
  pullbackCocycle E.ι (lineFrameCocycle a.U a.A)

/-- The true product cocycle representing omega-squared on the
same geometric atlas. It is a pullback of the ORIGINAL tensor cocycle,
rather than an independently chosen line. -/
private noncomputable abbrev originalOmegaSquaredCocycle :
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

/-- This is the ORIGINAL S6 Q1 determinant, in the actual pulled-back
omega chart-section module. No determinant scalar was introduced. -/
noncomputable def originalOmegaQuotientChartData :
    IntegralDeterminantData (𝓞 K) K
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule (originalDivisorOpens C E a)
          (originalOmegaCocycle C E a), ⊤)) :=
  originalQuotientChartSectionsData C E
    (omegaLine C).sheaf (omegaLine C).rankOne
    (originalOmegaCocycle C E a)
    (originalOmegaRestrictedChartIso C E a)

/-- This is the ORIGINAL S6 Q2 determinant, in the actual
omega-squared chart-section module on the SAME divisor. -/
noncomputable def originalOmegaSquaredQuotientChartData :
    IntegralDeterminantData (𝓞 K) K
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule (originalDivisorOpens C E a)
          (originalOmegaSquaredCocycle C E a), ⊤)) :=
  originalQuotientChartSectionsData C E
    (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredRestrictedChartIso C E a)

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

/-- The algebraic S6 quotient Q1 is literally the lattice of the
original canonical divisor chart determinant data. -/
@[simp] theorem originalOmegaQuotientChartData_lattice :
    (originalOmegaQuotientChartData C E a).lattice =
      omegaDivisorQuotient C E := rfl

/-- The omega-squared S6 quotient Q2 is likewise the original lattice,
with no replacement determinant normalization. -/
@[simp] theorem originalOmegaSquaredQuotientChartData_lattice :
    (originalOmegaSquaredQuotientChartData C E a).lattice =
      omegaSquaredDivisorQuotient C E := rfl

/-- A source-level executable *producer* (not a comparison assumption)
of the actual omega multiplication in finite-divisor chart coordinates.
All original geometrical frames come from `affineCommonFrames` applied to
the actual dualizing sheaf. -/
noncomputable def originalOmegaChartMultiplicationFromCurve :=
  originalOmegaChartMultiplication C E (originalOmegaFrames C E)

end ArithCoh.Mumford.OriginalS6Divisor
