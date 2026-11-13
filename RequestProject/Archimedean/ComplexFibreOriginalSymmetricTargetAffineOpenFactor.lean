import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGlobalAffineUniversal
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSurjective
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Original quotient: SCHEME factorization into an AFFINE CHART of a NONAFFINE target

The global q:B=X_C×_ℂX_C→Q_glued already factors an invariant map
B→Spec R, for arbitrary commutative R, as a genuine scheme morphism.

The next nonaffine case is a map f:B→Y to an arbitrary target SCHEME,
whose actual image is contained in ONE genuine affine target open V⊆Y.
The restriction f_V:B→V.toScheme is an actual SCHEME morphism,
not merely a continuous map into an underlying set. The original
swap invariance descends to f_V because the open immersion V.ι is
monic. The canonical isoSpec of V.toScheme reduces the factorization
to the existing global affine-target quotient theorem.

This source constructs an ACTUAL Q_glued→Y scheme morphism and proves
its exact factorization and uniqueness among all factors with image
inside V. This is stronger than continuous factorization but weaker
than the full NONAFFINE categorical quotient: if the image of f is
spread across several target affine opens, one must descend the
structure sheaf of q over each saturated W⊆Q and glue the factors.

No claim of arbitrary nonaffine target quotient is made.
Source U only; no Lean/Lake/CI/kernel verification.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {Y : Scheme}
  (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
  (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
  (V : Y.affineOpens)
  (hfV : Set.range f ⊆ (V.1 : Set Y))

/-- Actual original lift of f to the affine target open V. This is
built by the scheme open-immersion universal property, not a map
chosen pointwise on geometric complex points. -/
noncomputable def complexFibreOriginalSymmetricTargetChartSourceLift :
    complexFibreOriginalOrderedPairBase C σ ⟶ V.1.toScheme := by
  letI : IsOpenImmersion V.1.ι := inferInstance
  exact IsOpenImmersion.lift V.1.ι f (by
    simpa only [Scheme.Opens.range_ι] using hfV)

/-- The original SCHEME morphism is exactly the affine-chart inclusion
composed with the above genuine source lift. -/
theorem complexFibreOriginalSymmetricTargetChartSourceLift_fac :
    complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV ≫
      V.1.ι = f := by
  letI : IsOpenImmersion V.1.ι := inferInstance
  exact IsOpenImmersion.lift_fac V.1.ι f _

/-- The lifted original morphism is swap invariant at the SCHEME level.
Monicity of the actual affine target OPEN IMMERSION cancels V.ι.
There is no additional equivariance assumption on the lift. -/
theorem complexFibreOriginalSymmetricTargetChartSourceLift_swap :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV =
    complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV := by
  let l := complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV
  let j := V.1.ι
  letI : IsOpenImmersion j := inferInstance
  apply (cancel_mono j).1
  calc
    (complexFibreOriginalOrderedPairSwap C σ ≫ l) ≫ j =
      complexFibreOriginalOrderedPairSwap C σ ≫ (l ≫ j) := by rw [Category.assoc]
    _ = complexFibreOriginalOrderedPairSwap C σ ≫ f := by
      rw [complexFibreOriginalSymmetricTargetChartSourceLift_fac C σ f hf V hfV]
    _ = f := hf
    _ = l ≫ j :=
      (complexFibreOriginalSymmetricTargetChartSourceLift_fac C σ f hf V hfV).symm

/-- The true affine coordinate map of the same original f, obtained by
the canonical isoSpec of the ACTUAL target open V, is swap invariant. -/
theorem complexFibreOriginalSymmetricTargetChartAffine_fixed :
    complexFibreOriginalOrderedPairSwap C σ ≫
      (complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV ≫
        (V.1.toScheme).isoSpec.hom) =
      complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV ≫
        (V.1.toScheme).isoSpec.hom := by
  letI : IsAffine V.1.toScheme := V.2
  rw [Category.assoc,
    complexFibreOriginalSymmetricTargetChartSourceLift_swap C σ f hf V hfV]

/-- Actual ORIGINAL SCHEME factor Q_glued→Y for the first nonaffine
target case: f(B) is contained in a single genuine affine open V.
Construct through the true fixed-ring affine quotient factor, then
undo isoSpec and include the resulting scheme morphism in Y. -/
noncomputable def complexFibreOriginalSymmetricTargetChartFactor :
    complexFibreOriginalSymmetricGluedScheme C σ ⟶ Y := by
  letI : IsAffine V.1.toScheme := V.2
  let l := complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV
  let a := l ≫ (V.1.toScheme).isoSpec.hom
  let ha : complexFibreOriginalOrderedPairSwap C σ ≫ a = a :=
    complexFibreOriginalSymmetricTargetChartAffine_fixed C σ f hf V hfV
  exact (complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ a ha ≫
    (V.1.toScheme).isoSpec.inv) ≫ V.1.ι

/-- The newly constructed map is a real SCHEME factor, including
local rings, not merely the unique underlying continuous quotient
map. The affine quotient's original normalization supplies the
entire scheme-morphism equality q≫g=f. -/
theorem complexFibreOriginalSymmetricTargetChartFactor_fac :
    complexFibreOriginalGlobalSymmetricQuotient C σ ≫
      complexFibreOriginalSymmetricTargetChartFactor C σ f hf V hfV = f := by
  letI : IsAffine V.1.toScheme := V.2
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let l := complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV
  let a := l ≫ (V.1.toScheme).isoSpec.hom
  let ha : complexFibreOriginalOrderedPairSwap C σ ≫ a = a :=
    complexFibreOriginalSymmetricTargetChartAffine_fixed C σ f hf V hfV
  let gA := complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ a ha
  let e := (V.1.toScheme).isoSpec
  let j := V.1.ι
  have hAffine : q ≫ gA = a :=
    complexFibreOriginalSymmetricGlobalAffineTargetFactor_fac C σ a ha
  change q ≫ ((gA ≫ e.inv) ≫ j) = f
  calc
    q ≫ ((gA ≫ e.inv) ≫ j) = ((q ≫ gA) ≫ e.inv) ≫ j := by
      simp only [Category.assoc]
    _ = ((l ≫ e.hom) ≫ e.inv) ≫ j := by rw [hAffine]
    _ = l ≫ j := by simp only [Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = f :=
      complexFibreOriginalSymmetricTargetChartSourceLift_fac C σ f hf V hfV

/-- The image of the ORIGINAL constructed factor actually lands in
the SAME target affine open V, not merely in its closure. -/
theorem complexFibreOriginalSymmetricTargetChartFactor_image :
    Set.range (complexFibreOriginalSymmetricTargetChartFactor
      C σ f hf V hfV) ⊆ (V.1 : Set Y) := by
  letI : IsAffine V.1.toScheme := V.2
  intro y hy
  obtain ⟨x,rfl⟩ := hy
  change (V.1.ι
    ((complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ
      (complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV ≫
        (V.1.toScheme).isoSpec.hom)
      (complexFibreOriginalSymmetricTargetChartAffine_fixed C σ f hf V hfV) ≫
       (V.1.toScheme).isoSpec.inv) x)) ∈ V.1
  exact (by
    simpa only [Scheme.Opens.ι_apply] using
      (((complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ
        (complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV ≫
          (V.1.toScheme).isoSpec.hom)
        (complexFibreOriginalSymmetricTargetChartAffine_fixed C σ f hf V hfV) ≫
          (V.1.toScheme).isoSpec.inv) x).property))

/-- Uniqueness among ALL genuine quotient maps with image in the same
target affine open. A continuous quotient factor alone does not imply
this: we cancel the actual original global affine quotient after
restricting both candidate maps to V and using its isoSpec. -/
theorem complexFibreOriginalSymmetricTargetChartFactor_unique
    (g : complexFibreOriginalSymmetricGluedScheme C σ ⟶ Y)
    (hg : complexFibreOriginalGlobalSymmetricQuotient C σ ≫ g = f)
    (hgV : Set.range g ⊆ (V.1 : Set Y)) :
    g = complexFibreOriginalSymmetricTargetChartFactor C σ f hf V hfV := by
  letI : IsAffine V.1.toScheme := V.2
  let j := V.1.ι
  letI : IsOpenImmersion j := inferInstance
  let e := (V.1.toScheme).isoSpec
  let l := complexFibreOriginalSymmetricTargetChartSourceLift C σ f hf V hfV
  let l' : complexFibreOriginalSymmetricGluedScheme C σ ⟶ V.1.toScheme :=
    IsOpenImmersion.lift j g (by
      simpa only [Scheme.Opens.range_ι] using hgV)
  have hfac' : l' ≫ j = g := IsOpenImmersion.lift_fac j g _
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  have hEq : q ≫ l' = l := by
    apply (cancel_mono j).1
    calc
      (q ≫ l') ≫ j = q ≫ (l' ≫ j) := by rw [Category.assoc]
      _ = q ≫ g := by rw [hfac']
      _ = f := hg
      _ = l ≫ j :=
        (complexFibreOriginalSymmetricTargetChartSourceLift_fac C σ f hf V hfV).symm
  let a := l ≫ e.hom
  let ha : complexFibreOriginalOrderedPairSwap C σ ≫ a = a :=
    complexFibreOriginalSymmetricTargetChartAffine_fixed C σ f hf V hfV
  let bar := complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ a ha
  have hbar : l' ≫ e.hom = bar := by
    apply complexFibreOriginalSymmetricGlobalAffineTarget_cancel C σ a ha
      (l' ≫ e.hom) bar
    calc
      q ≫ (l' ≫ e.hom) = (q ≫ l') ≫ e.hom := by rw [Category.assoc]
      _ = a := by rw [hEq]
      _ = q ≫ bar :=
        (complexFibreOriginalSymmetricGlobalAffineTargetFactor_fac C σ a ha).symm
  calc
    g = l' ≫ j := hfac'.symm
    _ = ((l' ≫ e.hom) ≫ e.inv) ≫ j := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.id_comp]
    _ = (bar ≫ e.inv) ≫ j := by rw [hbar]
    _ = complexFibreOriginalSymmetricTargetChartFactor
      C σ f hf V hfV := rfl

end ArithCoh.Archimedean
