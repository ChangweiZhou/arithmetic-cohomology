import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGlobalAffineCocone
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGluedScheme
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairChartIdentification
import Mathlib.AlgebraicGeometry.Gluing

/-!
# GLOBAL original symmetric quotient: universal factorization into ANY AFFINE scheme

The ACTUAL original scheme objects are:
 B = X_C×_(Spec ℂ) X_C and its genuine factor exchange τ_B,
 Q = colimit_U Spec Γ(U×_(Spec ℂ)U, O)^τ_U,
 q:B→Q obtained from the SAME original local q_U maps and
 original source colimit iso γ:Bcolim≅B.

Iterations 64–67 prove the ACTUAL local affine-target
categorical quotient q_U:B_U→Q_U into ANY affine Spec R,
not assuming R carries a ℂ-algebra structure.

Iteration 68 proves that for any invariant ORIGINAL global
f:B→Spec R the unique local factors barf_U:Q_U→Spec R
are natural for the real original quotient transition maps
t_UV; they form an ACTUAL cocone of Q's genuine Scheme diagram.

This module attaches this cocone to the SAME quotient colimit:
  barf = colimit.desc(QDiagram, affineTargetCocone).

It proves q≫barf=f AS SCHEME MORPHISMS from B, using
the original true W_U affine opens covering all of B,
the exact j_U≫q=q_U≫i_U chart equality, actual local
q_U factorization, and the pinned Scheme.hom_ext_of_forall.

It also proves UNIQUE factorization: any g:Q→Spec R with
q≫g=f agrees with barf on each quotient colimit chart i_U,
because both become equal after the local q_U; iteration-67
local affine-target cancellation applies. Pinned
colimit.hom_ext then gives g=barf as whole scheme morphisms.

Thus this is the *global AFFINE-TARGET* categorical quotient
property for the SAME actual original global map q (U source).
It does not prove universal factorization into an arbitrary
NONAFFINE target Y, separatedness/properness of the glued
quotient, diagonal branch, or descent of the universal
degree-two Cartier divisor; those are separate next gates.

No Lean/Lake/CI, parser/elaboration or kernel/axiom check:
source candidates U only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {R : Type*} [CommRing R]
  (f : complexFibreOriginalOrderedPairBase C σ ⟶ Spec (CommRingCat.of R))
  (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)

/-- The GLOBAL factor from the SAME original glued quotient
scheme Q to ANY target affine Spec R, defined by the genuine
colimit universal property of the original invariant quotient
chart functor, not a separately postulated quotient. -/
noncomputable def complexFibreOriginalSymmetricGlobalAffineTargetFactor :
    complexFibreOriginalSymmetricGluedScheme C σ ⟶
      Spec (CommRingCat.of R) :=
  colimit.desc (complexFibreOriginalSymmetricQuotientDiagram C σ)
    (complexFibreOriginalSymmetricGlobalAffineTargetCocone C σ f hf)

/-- For every TRUE original quotient affine chart Q_U,
the newly produced GLOBAL barf restricts to EXACTLY
the same unique local barf_U from iteration 67. -/
theorem complexFibreOriginalSymmetricGlobalAffineTargetFactor_chart
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricGluedChart C σ U ≫
      complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ f hf =
    complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf U := by
  exact colimit.ι_desc
    (complexFibreOriginalSymmetricQuotientDiagram C σ)
    (complexFibreOriginalSymmetricGlobalAffineTargetCocone C σ f hf) U

/-- The SAME original GLOBAL q:B=X_C×X_C→Q factors
the literal invariant f:B→Spec R, as an equality of
entire original scheme morphisms. The comparison is
proved on the genuine original affine-open pair cover
W_U of B and transported through the already constructed
B_U≅W_U.toScheme, not just on ℂ-valued point pairs. -/
theorem complexFibreOriginalSymmetricGlobalAffineTargetFactor_fac :
    complexFibreOriginalGlobalSymmetricQuotient C σ ≫
      complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ f hf = f := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let g := complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ f hf
  apply Scheme.hom_ext_of_forall (q ≫ g) f
  intro x
  obtain ⟨U, hU⟩ := complexFibreOriginalSymmetricPairOpen_exists C σ x
  let W := complexFibreOriginalSymmetricPairOpen C σ U
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let e := complexFibreOriginalSymmetricPairChartIso C σ U
  letI : IsOpenImmersion j :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  have he : e.inv ≫ j = W.ι := by
    change (IsOpenImmersion.isoOfRangeEq j W.ι
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ U)).inv ≫ j = W.ι
    exact IsOpenImmersion.isoOfRangeEq_inv_fac j W.ι
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen C σ U)
  have hj : j ≫ (q ≫ g) = j ≫ f := by
    calc
      j ≫ (q ≫ g) = (j ≫ q) ≫ g := by rw [Category.assoc]
      _ = (complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          complexFibreOriginalSymmetricGluedChart C σ U) ≫ g := by
            rw [complexFibreOriginalGlobalSymmetricQuotient_chart C σ U]
      _ = complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          (complexFibreOriginalSymmetricGluedChart C σ U ≫ g) := by
            rw [Category.assoc]
      _ = complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
          complexFibreOriginalSymmetricGlobalAffineChartFactor C σ f hf U := by
            rw [complexFibreOriginalSymmetricGlobalAffineTargetFactor_chart C σ f hf U]
      _ = j ≫ f :=
            complexFibreOriginalSymmetricGlobalAffineChartFactor_fac C σ f hf U
  refine ⟨W, hU, ?_⟩
  calc
    W.ι ≫ (q ≫ g) = (e.inv ≫ j) ≫ (q ≫ g) := by rw [he]
    _ = (e.inv ≫ j) ≫ f := by rw [Category.assoc, hj]
    _ = W.ι ≫ f := by rw [he]

/-- Any TWO actual Q→Spec R maps equal after original q
are equal AS SCHEME MORPHISMS. Compare on every original
quotient-colimit chart Q_U and use the local affine-target
cancellation of q_U, then pinned colimit.hom_ext. -/
theorem complexFibreOriginalSymmetricGlobalAffineTarget_cancel
    (g h : complexFibreOriginalSymmetricGluedScheme C σ ⟶
      Spec (CommRingCat.of R))
    (hgh : complexFibreOriginalGlobalSymmetricQuotient C σ ≫ g =
      complexFibreOriginalGlobalSymmetricQuotient C σ ≫ h) :
    g = h := by
  apply colimit.hom_ext
  intro U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let i := complexFibreOriginalSymmetricGluedChart C σ U
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  apply complexFibreOriginalSymmetricLocalAffineTarget_cancel C σ U
    (i ≫ g) (i ≫ h)
  calc
    qU ≫ (i ≫ g) = (qU ≫ i) ≫ g := by rw [Category.assoc]
    _ = (j ≫ q) ≫ g := by
      rw [complexFibreOriginalGlobalSymmetricQuotient_chart C σ U]
    _ = j ≫ (q ≫ g) := by rw [Category.assoc]
    _ = j ≫ (q ≫ h) := by rw [hgh]
    _ = (j ≫ q) ≫ h := by rw [Category.assoc]
    _ = (qU ≫ i) ≫ h := by
      rw [complexFibreOriginalGlobalSymmetricQuotient_chart C σ U]
    _ = qU ≫ (i ≫ h) := by rw [Category.assoc]

/-- Full ORIGINAL global AFFINE-TARGET universal property
for the same finite-swap quotient candidate q:B→Q_glued:
every invariant B→Spec R has a UNIQUE factor Q→Spec R.
R is any commutative ring; no ℂ-algebra structure was assumed.

This is source-only U. It is not the corresponding theorem
for arbitrary, possibly NONAFFINE scheme targets. -/
theorem complexFibreOriginalSymmetricGlobalAffineTarget_existsUnique :
    ∃! g : complexFibreOriginalSymmetricGluedScheme C σ ⟶
        Spec (CommRingCat.of R),
      complexFibreOriginalGlobalSymmetricQuotient C σ ≫ g = f := by
  refine ⟨complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ f hf,
    complexFibreOriginalSymmetricGlobalAffineTargetFactor_fac C σ f hf, ?_⟩
  intro g hg
  apply complexFibreOriginalSymmetricGlobalAffineTarget_cancel C σ
    f hf g (complexFibreOriginalSymmetricGlobalAffineTargetFactor C σ f hf)
  exact hg.trans
    (complexFibreOriginalSymmetricGlobalAffineTargetFactor_fac C σ f hf).symm

end ArithCoh.Archimedean
