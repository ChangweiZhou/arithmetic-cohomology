import ActualGaloisUnits
import ActualInitialThetaGaussianPilot
import ActualLocalFieldRealization
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The actual theta-cover radical fields K_N and J_N

EtTh§1pp12-13,16: K_N=K(zeta_N,q_X^(1/N)) and
J_N=K_N(a^(1/N):a in K_N^times). We use the CANONICAL all-root
presentation in the original p-adic algebraic closure, retaining every
root-of-unity ambiguity and its genuine GK action. No anonymous finite
field is substituted. J_N is not declared finite by an axiom: its standard
local-field finiteness is a separately accepted genuine earlier statement
if used in subsequent formal geometry. The definitions/actions here do not
assume any theta/q comparison or bound.
-/
noncomputable section
namespace Iut.SourceFaithful.ActualThetaRadicalFields

open ActualGaloisUnits IntermediateField

variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ) (N : ℕ)

/-- ALL true N-th roots of the ORIGINAL Tate parameter and ALL actual N-th roots of unity. -/
def roots : Set (PadicAlgCl p) := {x | x^N = ((q:K):PadicAlgCl p) ∨ x^N = 1}

/-- The actual canonical theta-cover field K_N in the original algebraic closure. -/
def tateField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  K ⊔ IntermediateField.adjoin ℚ_[p] (roots p K q N)

/-- The actual source K_N^times radical set, before any choices or quotient. -/
def unitRoots : Set (PadicAlgCl p) := {x | x ≠ 0 ∧ x^N ∈ tateField p K q N}

/-- The actual source J_N obtained by adjoining EVERY N-th root of EVERY nonzero K_N element. -/
def radicalField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  tateField p K q N ⊔ IntermediateField.adjoin ℚ_[p] (unitRoots p K q N)

theorem ground_le_tate : K ≤ tateField p K q N := le_sup_left

theorem tate_le_radical : tateField p K q N ≤ radicalField p K q N := le_sup_left

/-- Every original normalized root remains an actual element of K_N. -/
theorem root_mem_tate {x : PadicAlgCl p} (hx : x ∈ roots p K q N) :
    x ∈ tateField p K q N :=
  (show IntermediateField.adjoin ℚ_[p] (roots p K q N) ≤ tateField p K q N from le_sup_right)
    (IntermediateField.subset_adjoin ℚ_[p] _ hx)

/-- Every original unit root remains an actual element of J_N, before invariants/mu quotients. -/
theorem unitRoot_mem_radical {x : PadicAlgCl p} (hx : x ∈ unitRoots p K q N) :
    x ∈ radicalField p K q N :=
  (show IntermediateField.adjoin ℚ_[p] (unitRoots p K q N) ≤ radicalField p K q N from le_sup_right)
    (IntermediateField.subset_adjoin ℚ_[p] _ hx)

/-- Finite N>0 gives a finite ACTUAL root set; no orbit is discarded. -/
theorem roots_finite (hN : 0 < N) : (roots p K q N).Finite := by
  have h (a : PadicAlgCl p) : Set.Finite {x : PadicAlgCl p | x^N = a} := by
    simpa only [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_C,sub_eq_zero] using
      Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero hN a)
  exact (h ((q:K):PadicAlgCl p)).union (h 1)

/-- Original theta-cover K_N is genuinely finite over Qp when the actual ground K is. -/
theorem tateField_finite [FiniteDimensional ℚ_[p] K] (hN : 0 < N) :
    FiniteDimensional ℚ_[p] (tateField p K q N) := by
  haveI := (roots_finite p K q N hN).fintype
  haveI := IntermediateField.finiteDimensional_adjoin (K:=ℚ_[p])
    (S:=roots p K q N) (fun x _ => Algebra.IsIntegral.isIntegral (R:=ℚ_[p]) x)
  exact IntermediateField.finiteDimensional_sup _ _

/-- The FULL actual local Galois group preserves every root in the source field construction. -/
theorem roots_galois (σ : GK p K) {x : PadicAlgCl p} (hx : x ∈ roots p K q N) :
    σ x ∈ roots p K q N := by
  rcases hx with h | h
  · left
    rw[←map_pow,h]
    exact σ.commutes q.val
  · right
    rw[←map_pow,h,map_one]

/-- Thus the source K_N is stable under every actual GK element, not merely a chosen field map. -/
theorem tateField_galois (σ : GK p K) {x : PadicAlgCl p} (hx : x ∈ tateField p K q N) :
    σ x ∈ tateField p K q N := by
  have hle : tateField p K q N ≤ (tateField p K q N).comap (σ.restrictScalars ℚ_[p]).toAlgHom := by
    refine sup_le ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro a ha
      change σ a ∈ tateField p K q N
      have he : σ a = a := σ.commutes (⟨a,ha⟩ : K)
      rw[he]
      exact ground_le_tate p K q N ha
    · intro a ha
      exact root_mem_tate p K q N (roots_galois p K q N σ ha)
  exact hle hx

/-- The source unit-radical set is stable under the SAME original Galois action. -/
theorem unitRoots_galois (σ : GK p K) {x : PadicAlgCl p} (hx : x ∈ unitRoots p K q N) :
    σ x ∈ unitRoots p K q N := by
  refine ⟨(map_ne_zero σ).mpr hx.1,?_⟩
  rw[←map_pow]
  exact tateField_galois p K q N σ hx.2

/-- The whole actual J_N remains genuinely Galois-stable, retaining every radical. -/
theorem radicalField_galois (σ : GK p K) {x : PadicAlgCl p} (hx : x ∈ radicalField p K q N) :
    σ x ∈ radicalField p K q N := by
  have hle : radicalField p K q N ≤ (radicalField p K q N).comap (σ.restrictScalars ℚ_[p]).toAlgHom := by
    refine sup_le ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro a ha
      exact tate_le_radical p K q N (tateField_galois p K q N σ ha)
    · intro a ha
      exact unitRoot_mem_radical p K q N (unitRoots_galois p K q N σ ha)
  exact hle hx

section InitialTheta
universe u
open NumberField Iut.LocalConstruct ActualInitialThetaGaussianPilot ActualLocalFieldRealization
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (htwo : Iut.TwoTorsionRational D)
variable (prime : Nat.Primes) (w : FinitePlace D.Kt) [Fact (residueChar w = prime)]

/-- The ORIGINAL Tate parameter in its true selected completion image; not a free scalar. -/
def originalParameter : (completionImage prime w)ˣ :=
  Units.map (completionImageEquiv prime w).toMonoidHom (qrootUnit D htwo w ^ (2*D.ℓ))

/-- At a bad place the defining parameter is literally the embedded ORIGINAL Tate q_X. -/
theorem originalParameter_tate (hw : Iut.IsBadK D w) :
    (((originalParameter D htwo prime w : (completionImage prime w)ˣ) : completionImage prime w) :
      PadicAlgCl prime) = completionEmbedding prime w ((D.tate.S w hw).t.q : Iut.localCompletion w) := by
  change completionEmbedding prime w ((Iut.qrootOf D htwo w) ^ (2*D.ℓ)) = _
  rw[Iut.qrootOf_spec D htwo hw]

/-- The actual source K_N for the ORIGINAL initial-Theta local Tate parameter. -/
def originalTateField (N : ℕ) :=
  tateField prime (completionImage prime w) (originalParameter D htwo prime w) N

/-- The actual source J_N for that SAME original normalized local parameter/field. -/
def originalRadicalField (N : ℕ) :=
  radicalField prime (completionImage prime w) (originalParameter D htwo prime w) N

/-- The ORIGINAL source K_N is a genuinely finite extension, with no finite-field proxy. -/
theorem originalTateField_finite (N : ℕ) (hN : 0 < N) :
    FiniteDimensional ℚ_[prime] (originalTateField D htwo prime w N) := by
  haveI := completionImage_finite prime w
  exact tateField_finite prime (completionImage prime w)
    (originalParameter D htwo prime w) N hN

/-- The original prescribed2ell root is present in the actual2ell theta-cover field. -/
theorem original_underlined_mem : completionEmbedding prime w (Iut.qrootOf D htwo w) ∈
    originalTateField D htwo prime w (2*D.ℓ) := by
  apply root_mem_tate
  left
  change (completionEmbedding prime w (Iut.qrootOf D htwo w)) ^ (2*D.ℓ) =
    completionEmbedding prime w ((Iut.qrootOf D htwo w) ^ (2*D.ℓ))
  exact (map_pow (completionEmbedding prime w) _ _).symm

end InitialTheta

end Iut.SourceFaithful.ActualThetaRadicalFields

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.roots
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.tateField
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.unitRoots
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.radicalField
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.ground_le_tate
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.tate_le_radical
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.root_mem_tate
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.unitRoot_mem_radical
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.roots_finite
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.tateField_finite
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.roots_galois
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.tateField_galois
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.unitRoots_galois
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.radicalField_galois
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.originalParameter
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.originalParameter_tate
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.originalTateField
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.originalRadicalField
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.originalTateField_finite
#print axioms Iut.SourceFaithful.ActualThetaRadicalFields.original_underlined_mem
