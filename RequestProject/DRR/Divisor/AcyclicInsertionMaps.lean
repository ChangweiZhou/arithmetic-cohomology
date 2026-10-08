module

public import RequestProject.DRR.Divisor.NormLineProjective
public import RequestProject.DRR.InsertionMaps.ExactRow

/-!
# An actual geometric divisor-insertion determinant map on the acyclic locus

The row is made from the actual cohomology maps of the geometric insertion
sequence and the proved closed-immersion transport. Vanishing of H¹(N(-D))
is the explicit hypothesis which makes H⁰(N) onto H⁰(D,N|D). Finiteness and
finite-flat support give a projective quotient and therefore an integral
section. The resulting determinant map is section-independent. It is a map
on actual H⁰ determinant lattices, not yet its comparison with the separately
constructed S6 finite-model determinant or a full geometric DRR theorem.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct
set_option maxHeartbeats 800000

namespace ArithCoh.DRR.Divisor
open InsertionMaps SerreLambda

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)
  (N : X.Modules) (hN : LocallyRankOne N)

/-- The actual degree-zero cohomology map of the divisor kernel inclusion. -/
def acyclicInsertionInjection :
    HR (baseHom p) (twistDown E.ι N) 0 →ₗ[R] HR (baseHom p) N 0 :=
  H'mapR (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f
    (insertion_comm₁ E N) 0 ⊤

/-- The actual restriction map, still expressed as cohomology on `X`. -/
def insertionRestrictionOnX :
    HR (baseHom p) N 0 →ₗ[R] HR (baseHom p) (restrictQuot E.ι N) 0 :=
  H'mapR (baseAction (baseHom p) N) (baseAction (baseHom p) (restrictQuot E.ι N))
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g
    (insertion_comm₂ E N) 0 ⊤

/-- Restriction to the actual divisor cohomology via closed-immersion transport. -/
def acyclicInsertionRestriction :
    HR (baseHom p) N 0 →ₗ[R]
      HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0 :=
  (restrictQuot_linearEquiv E.ι p N 0).toLinearMap ∘ₗ insertionRestrictionOnX E N

include hN in
theorem acyclicInsertionInjection_injective :
    Function.Injective (acyclicInsertionInjection E N) := by
  exact H'mapR_f_zero_injective (abelianInsertionSequence_shortExact E.ι N hN)
    _ _ (insertion_comm₁ E N) ⊤

include hN in
theorem insertionRestrictionOnX_exact :
    Function.Exact (acyclicInsertionInjection E N) (insertionRestrictionOnX E N) := by
  exact LinearMap.exact_iff.mpr
    (range_H'mapR_f_eq_ker_H'mapR_g (abelianInsertionSequence_shortExact E.ι N hN)
      _ _ _ (insertion_comm₁ E N) (insertion_comm₂ E N) 0 ⊤).symm

include hN in
theorem acyclicInsertionRestriction_exact :
    Function.Exact (acyclicInsertionInjection E N) (acyclicInsertionRestriction E N) := by
  intro x
  have he : (restrictQuot_linearEquiv E.ι p N 0)
      (insertionRestrictionOnX E N x) = 0 ↔ insertionRestrictionOnX E N x = 0 :=
    (restrictQuot_linearEquiv E.ι p N 0).map_eq_zero_iff
  exact he.trans (insertionRestrictionOnX_exact E N hN x)

variable [Subsingleton (HR (baseHom p) (twistDown E.ι N) 1)]

include hN in
/-- H¹ vanishing, applied to the actual connecting map, proves surjectivity. -/
theorem insertionRestrictionOnX_surjective :
    Function.Surjective (insertionRestrictionOnX E N) := by
  have hr := range_H'mapR_g_eq_ker_extConnR
    (abelianInsertionSequence_shortExact E.ι N hN)
    (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
    (baseAction (baseHom p) (restrictQuot E.ι N))
    (insertion_comm₁ E N) (insertion_comm₂ E N) 0 ⊤
  change LinearMap.range (insertionRestrictionOnX E N) = _ at hr
  rw [← LinearMap.range_eq_top, hr, LinearMap.ker_eq_top]
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

include hN in
theorem acyclicInsertionRestriction_surjective :
    Function.Surjective (acyclicInsertionRestriction E N) :=
  (restrictQuot_linearEquiv E.ι p N 0).surjective.comp
    (insertionRestrictionOnX_surjective E N hN)

include E hN in
/-- Vanishing for the supported divisor quotient and the actual long exact
sequence also force H¹(N) to vanish on this acyclic insertion locus. -/
theorem acyclicInsertionH1_subsingleton : Subsingleton (HR (baseHom p) N 1) := by
  haveI := E.restrictQuot_H_subsingleton N hN 1 one_pos
  let f := H'mapR (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f
    (insertion_comm₁ E N) 1 ⊤
  let g := H'mapR (baseAction (baseHom p) N) (baseAction (baseHom p) (restrictQuot E.ι N))
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g
    (insertion_comm₂ E N) 1 ⊤
  have hr : LinearMap.range f = LinearMap.ker g :=
    range_H'mapR_f_eq_ker_H'mapR_g (abelianInsertionSequence_shortExact E.ι N hN)
      _ _ _ (insertion_comm₁ E N) (insertion_comm₂ E N) 1 ⊤
  have hg : LinearMap.ker g = ⊤ := by
    rw [LinearMap.ker_eq_top]
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  have hs : Function.Surjective f := LinearMap.range_eq_top.mp (hr.trans hg)
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, ha⟩ := hs x
  obtain ⟨b, hb⟩ := hs y
  exact ha.symm.trans ((congrArg f (Subsingleton.elim a b)).trans hb)

/-- An actual geometric exact row, with target on the divisor itself. -/
def acyclicInsertionRow : ExactRow R
    (HR (baseHom p) (twistDown E.ι N) 0) (HR (baseHom p) N 0)
    (HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0) where
  i := acyclicInsertionInjection E N
  q := acyclicInsertionRestriction E N
  injective := acyclicInsertionInjection_injective E N hN
  surjective := acyclicInsertionRestriction_surjective E N hN
  exact := acyclicInsertionRestriction_exact E N hN

variable [IsDomain R] [IsDedekindDomain R]
  (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
  [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 0)]
  [Module.Finite R (HR (baseHom p) N 0)]

omit [Module.Finite R (HR (baseHom p) (twistDown E.ι N) 0)] in
include hN in
/-- Finite-flat divisor support produces the projective integral quotient. -/
theorem acyclicInsertionQuotient_projective : Module.Projective R
    (HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI : Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1) :=
    module_finite_of_subsingleton
  haveI := finite_restrict_H0 E N hN
  exact H0_projective E _ (pullback_locallyRankOne E.ι N hN)

/-- Choose a generic basis of an actual finite cohomology module. The
invertible determinant lattice is proved by `ofBasis`; no comparison scalar
or integral generator is chosen. This is the same coordinate recipe as the
existing S6 constructor, without importing its unrelated Serre-map producer. -/
def acyclicDeterminantData (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IntegralDeterminantData R K M :=
  IntegralDeterminantData.ofBasis R K M ((canBasis R K M).reindex (Fintype.equivFin _))

/-- Generic coordinates chosen for the actual first H⁰ determinant lattice. -/
abbrev acyclicKernelData :=
  acyclicDeterminantData (R := R) K (HR (baseHom p) (twistDown E.ι N) 0)

/-- Generic coordinates chosen for the actual middle H⁰ determinant lattice. -/
abbrev acyclicMiddleData := acyclicDeterminantData (R := R) K (HR (baseHom p) N 0)

/-- Generic coordinates chosen for the actual supported H⁰ determinant lattice. -/
def acyclicQuotientData : IntegralDeterminantData R K
    (HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI : Module.Finite R (HR (baseHom p) (twistDown E.ι N) 1) :=
    module_finite_of_subsingleton
  haveI := finite_restrict_H0 E N hN
  exact acyclicDeterminantData K _

/-- The actual integral determinant insertion for the geometric acyclic row.
Only generic coordinates and an integral section are chosen. -/
def acyclicInsertionDeterminant :
    ((acyclicKernelData E N K).lattice ⊗[R]
      (acyclicQuotientData (K := K) E N (hN := hN)).lattice) ≃ₗ[R]
      (acyclicMiddleData (p := p) N K).lattice := by
  haveI := acyclicInsertionQuotient_projective E N hN
  exact rowDeterminantMap (acyclicKernelData E N K) (acyclicMiddleData (p := p) N K)
    (acyclicQuotientData (K := K) E N (hN := hN)) (acyclicInsertionRow E N hN)
    (acyclicInsertionRow E N hN).chooseSection

/-- Every integral splitting of the geometric row gives exactly this map. -/
theorem acyclicInsertionDeterminant_eq_of_section
    (s : (acyclicInsertionRow E N hN).Section) :
    acyclicInsertionDeterminant (K := K) E N (hN := hN) =
      rowDeterminantMap (acyclicKernelData E N K) (acyclicMiddleData (p := p) N K)
        (acyclicQuotientData (K := K) E N (hN := hN)) (acyclicInsertionRow E N hN) s := by
  unfold acyclicInsertionDeterminant
  exact rowDeterminantMap_section_independent _ _ _ _ _ _

end ArithCoh.DRR.Divisor
