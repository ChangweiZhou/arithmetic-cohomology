module

public import RequestProject.Mumford.OriginalS6ChartRefinementMultiplication
public import RequestProject.Mumford.OriginalS6OmegaTwoAtlasNormNaturality
public import RequestProject.RelativeCanonical.LineCoordinates
public import RequestProject.DRR.Divisor.PullbackChart

/-!
# G1.9: ORIGINAL omega cocycle restrictions on a true two-atlas refinement

The previous module constructed a concrete section-refinement
homomorphism and proved that ACTUAL chart multiplication commutes
with it. The only geometric hypotheses were literal restriction
of cocycle transitions, not an arbitrary norm map.

Here those hypotheses are DERIVED for original omega itself.

1. If a line sheaf has a genuine original frame A_i on U_i
   and one restricts those very same frames to smaller V_j,
   its new transition on V_j ∩ V_k is the literal restriction
   of the old transition on U_(τj) ∩ U_(τk).
   The proof uses the project's `lineTransition_res`, not
   a supplied transition function.
2. Pullback along ANY genuine scheme morphism f preserves
   that exact restriction equation, via the native
   `DRR.Divisor.app_resO`.
3. Applied to E.ι : E → C.X, this supplies the actual
   hypotheses for BOTH outer refinements
      a → left(a,b),    b → right(a,b),
   where left and right are the actual pairwise-intersection
   affine opens of the ORIGINAL projective LCI curve.
4. Squared-omega restrictions are automatically the products
   of TWO identical original omega restrictions, using
   ring-homomorphism compatibility of the original sections.

This is a real geometric specialization, not just another
repackaging of an abstract multiplication square. The direct
chart-refinement multiplication equality follows in the next
module. Identifying the resulting actual restriction map with
the already constructed intrinsic-sheaf chart-change arrow is
the remaining map-comparison obligation for the original
G1.9 outer naturality, followed by norm descent.

Source candidates only; no Lean compilation, Lake or Actions.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Mumford.OriginalS6Divisor

section NativeFrameRestriction

variable {X : Scheme.{0}} {F : X.Modules}
  {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι)
  (hτ : ∀ j, V j ≤ U (τ j))
  (A : ∀ i, ModuleTrivialOn F (U i))

/-- No transition data is postulated: restricting the ACTUAL
original frames produces precisely the restriction of
`lineTransition A_(τj) A_(τk)` on each refined overlap. -/
theorem lineFrameCocycle_refines_original :
    ChartCocycleRefines U V τ hτ
      (lineFrameCocycle U A)
      (lineFrameCocycle V
        (fun j => (A (τ j)).mono (hτ j))) := by
  intro j k
  change
    lineTransition ((A (τ j)).mono (hτ j))
      ((A (τ k)).mono (hτ k)) (V j ⊓ V k)
        inf_le_left inf_le_right =
      resO (inf_le_inf (hτ j) (hτ k))
        (lineTransition (A (τ j)) (A (τ k))
          (U (τ j) ⊓ U (τ k))
            inf_le_left inf_le_right)
  simpa only [lineTransition, ModuleTrivialOn.mono] using
    (lineTransition_res (A (τ j)) (A (τ k))
      (U (τ j) ⊓ U (τ k)) (V j ⊓ V k)
      inf_le_left inf_le_right
      (inf_le_inf (hτ j) (hτ k))).symm

end NativeFrameRestriction

section GenuineSchemePullback

variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {ι κ : Type}
  (U : ι → X.Opens) (V : κ → X.Opens)
  (τ : κ → ι)
  (hτ : ∀ j, V j ≤ U (τ j))

/-- Pulling back an ACTUAL cocycle restriction along the
original Cartier immersion preserves the SAME restriction
identity on the genuine inverse-image open subsets. -/
theorem pullbackCocycle_refines_original
    (g : ChartCocycle U) (g' : ChartCocycle V)
    (h : ChartCocycleRefines U V τ hτ g g') :
    ChartCocycleRefines
      (fun i => f ⁻¹ᵁ U i)
      (fun j => f ⁻¹ᵁ V j)
      τ (fun j => f.preimage_mono (hτ j))
      (pullbackCocycle f g)
      (pullbackCocycle f g') := by
  intro j k
  change f.app (V j ⊓ V k) (g'.transition j k) =
    resO (inf_le_inf
      (f.preimage_mono (hτ j)) (f.preimage_mono (hτ k)))
      (f.app (U (τ j) ⊓ U (τ k))
        (g.transition (τ j) (τ k)))
  rw [h j k, app_resO]
  rfl

/-- Actual product of two source cocycles also refines with
the SAME geometric transition restriction, with no
new squared gauge unit. -/
theorem productChartCocycle_refines_original
    (g₁ g₂ : ChartCocycle U)
    (h₁ h₂ : ChartCocycle V)
    (hg₁ : ChartCocycleRefines U V τ hτ g₁ h₁)
    (hg₂ : ChartCocycleRefines U V τ hτ g₂ h₂) :
    ChartCocycleRefines U V τ hτ
      (productChartCocycle g₁ g₂)
      (productChartCocycle h₁ h₂) := by
  intro j k
  change h₁.transition j k * h₂.transition j k =
    resO (inf_le_inf (hτ j) (hτ k))
      (g₁.transition (τ j) (τ k) *
        g₂.transition (τ j) (τ k))
  rw [hg₁ j k, hg₂ j k, map_mul]

end GenuineSchemePullback

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a b : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalSeparated : C.X.IsSeparated :=
  ArithCoh.ClosedImmersion.arithmeticCurve_isSeparated
    C.toProjectiveFlatRelativeCurve

/-- FIRST outer restriction a → left(a,b), on actual original
finite Cartier divisor omega cocycle. Its transition equations
are proved from the original a-frames, not assumed. -/
theorem originalLeftDivisorOmegaCocycle_refines :
    ChartCocycleRefines
      (originalDivisorOpens C E a)
      (originalDivisorOpens C E (twoAtlasLeftAffineFrames C a b))
      Prod.fst
      (fun ij => E.ι.preimage_mono (inf_le_left :
        twoAtlasOpens C a b ij ≤ a.U ij.1))
      (originalOmegaCocycle C E a)
      (originalOmegaCocycle C E
        (twoAtlasLeftAffineFrames C a b)) := by
  exact pullbackCocycle_refines_original E.ι
    a.U (twoAtlasOpens C a b) Prod.fst
    (fun ij => inf_le_left)
    (lineFrameCocycle a.U a.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasLeftFrames C a b))
    (lineFrameCocycle_refines_original
      a.U (twoAtlasOpens C a b) Prod.fst
      (fun ij => inf_le_left) a.A)

/-- SECOND outer restriction b → right(a,b), on the actual
original omega sheaf restricted to the SAME original
Cartier divisor E. Its transition equation is independent
of the first cover's choice of frames. -/
theorem originalRightDivisorOmegaCocycle_refines :
    ChartCocycleRefines
      (originalDivisorOpens C E b)
      (originalDivisorOpens C E (twoAtlasRightAffineFrames C a b))
      Prod.snd
      (fun ij => E.ι.preimage_mono (inf_le_right :
        twoAtlasOpens C a b ij ≤ b.U ij.2))
      (originalOmegaCocycle C E b)
      (originalOmegaCocycle C E
        (twoAtlasRightAffineFrames C a b)) := by
  exact pullbackCocycle_refines_original E.ι
    b.U (twoAtlasOpens C a b) Prod.snd
    (fun ij => inf_le_right)
    (lineFrameCocycle b.U b.A)
    (lineFrameCocycle (twoAtlasOpens C a b)
      (twoAtlasRightFrames C a b))
    (lineFrameCocycle_refines_original
      b.U (twoAtlasOpens C a b) Prod.snd
      (fun ij => inf_le_right) b.A)

/-- The actual original omega² cocycle respects the FIRST
restriction because it is the SQUARE of the very same
omega transition, with the genuine original tensor law. -/
theorem originalLeftDivisorOmegaSquaredCocycle_refines :
    ChartCocycleRefines
      (originalDivisorOpens C E a)
      (originalDivisorOpens C E (twoAtlasLeftAffineFrames C a b))
      Prod.fst
      (fun ij => E.ι.preimage_mono (inf_le_left :
        twoAtlasOpens C a b ij ≤ a.U ij.1))
      (originalOmegaSquaredCocycle C E a)
      (originalOmegaSquaredCocycle C E
        (twoAtlasLeftAffineFrames C a b)) := by
  simpa only [originalOmegaSquaredCocycle_eq_product] using
    productChartCocycle_refines_original
      (originalDivisorOpens C E a)
      (originalDivisorOpens C E (twoAtlasLeftAffineFrames C a b))
      Prod.fst
      (fun ij => E.ι.preimage_mono (inf_le_left :
        twoAtlasOpens C a b ij ≤ a.U ij.1))
      (originalOmegaCocycle C E a)
      (originalOmegaCocycle C E a)
      (originalOmegaCocycle C E (twoAtlasLeftAffineFrames C a b))
      (originalOmegaCocycle C E (twoAtlasLeftAffineFrames C a b))
      (originalLeftDivisorOmegaCocycle_refines C E a b)
      (originalLeftDivisorOmegaCocycle_refines C E a b)

/-- Same squared transition calculation for the SECOND outer
cover restriction b → right(a,b). -/
theorem originalRightDivisorOmegaSquaredCocycle_refines :
    ChartCocycleRefines
      (originalDivisorOpens C E b)
      (originalDivisorOpens C E (twoAtlasRightAffineFrames C a b))
      Prod.snd
      (fun ij => E.ι.preimage_mono (inf_le_right :
        twoAtlasOpens C a b ij ≤ b.U ij.2))
      (originalOmegaSquaredCocycle C E b)
      (originalOmegaSquaredCocycle C E
        (twoAtlasRightAffineFrames C a b)) := by
  simpa only [originalOmegaSquaredCocycle_eq_product] using
    productChartCocycle_refines_original
      (originalDivisorOpens C E b)
      (originalDivisorOpens C E (twoAtlasRightAffineFrames C a b))
      Prod.snd
      (fun ij => E.ι.preimage_mono (inf_le_right :
        twoAtlasOpens C a b ij ≤ b.U ij.2))
      (originalOmegaCocycle C E b)
      (originalOmegaCocycle C E b)
      (originalOmegaCocycle C E (twoAtlasRightAffineFrames C a b))
      (originalOmegaCocycle C E (twoAtlasRightAffineFrames C a b))
      (originalRightDivisorOmegaCocycle_refines C E a b)
      (originalRightDivisorOmegaCocycle_refines C E a b)

end ArithCoh.Mumford.OriginalS6Divisor
