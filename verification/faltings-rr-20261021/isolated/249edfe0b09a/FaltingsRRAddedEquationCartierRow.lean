import RequestProject.SerreLambda.RegularSequenceDimension
import Lean.Util.CollectAxioms

/-! Source-only bisection of the saved one-step candidate. These are its
unchanged literal Cartier-row definitions and proof, separated from the
unaccepted signed top-cochain attachment. Covers n=0 as well as n>0. -/
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
abbrev oldEquations : Fin n → B := fun j => F j.castSucc
variable (hF : RegularEquationFamily (n + 1) F)

/-- Original equation ideal inclusion after adjoining the actual last equation. -/
theorem oldIdeal_le :
    Ideal.span (Set.range (oldEquations F)) ≤ Ideal.span (Set.range F) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact Ideal.subset_span ⟨j.castSucc,rfl⟩

/-- The literal quotient map B/(f) → B/(f,t). -/
def cartierProjection :
    (B ⧸ Ideal.span (Set.range (oldEquations F))) →ₗ[B]
      B ⧸ Ideal.span (Set.range F) :=
  (Ideal.span (Set.range (oldEquations F))).mapQ
    (Ideal.span (Set.range F)) LinearMap.id (oldIdeal_le F)

/-- The literal original last-equation multiplication, not a duality map. -/
def cartierMultiplication :
    (B ⧸ Ideal.span (Set.range (oldEquations F))) →ₗ[B]
      B ⧸ Ideal.span (Set.range (oldEquations F)) :=
  F (Fin.last n) • LinearMap.id

theorem cartierProjection_augmentation
    (z : EquationTerm B (n + 1) 0) :
    cartierProjection F (equationAugmentation (oldEquations F) z) =
      equationAugmentation F z := rfl

theorem oldAugmentation_appendedDifferential
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) :
    equationAugmentation (oldEquations F) (equationDifferential F 0 (x,y)) =
      cartierMultiplication F (equationAugmentation (oldEquations F) y) := by
  change equationAugmentation (oldEquations F)
    (equationDifferential (oldEquations F) 0 x + F (Fin.last n) • y) = _
  rw [map_add, map_smul,
    (equationAugmentation_exact (oldEquations F) _).mpr ⟨x,rfl⟩, zero_add]
  rfl

def cartierRow : ShortComplex (ModuleCat B) :=
  ShortComplex.moduleCatMk (cartierMultiplication F) (cartierProjection F) (by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := (equationAugmentation_surjective (oldEquations F)) x
    change cartierProjection F (cartierMultiplication F
      (equationAugmentation (oldEquations F) y)) = 0
    rw [← oldAugmentation_appendedDifferential F 0 y,
      cartierProjection_augmentation]
    exact (equationAugmentation_exact F _).mpr ⟨(0,y),rfl⟩)

include hF in
/-- The literal Cartier quotient row is short exact by the original regular
last equation and the exactness of the retained appended resolution. -/
theorem cartierRow_shortExact : (cartierRow F).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr
    ((quotient_regular_iff (Ideal.span (Set.range (oldEquations F)))
      (F (Fin.last n))).mpr hF.2)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    intro z
    obtain ⟨x,rfl⟩ := equationAugmentation_surjective F z
    exact ⟨equationAugmentation (oldEquations F) x,rfl⟩)
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro z hz
    obtain ⟨x,rfl⟩ := equationAugmentation_surjective (oldEquations F) z
    change equationAugmentation F x = 0 at hz
    obtain ⟨⟨a,b⟩,hab⟩ := (equationAugmentation_exact F x).mp hz
    refine ⟨equationAugmentation (oldEquations F) b, ?_⟩
    change cartierMultiplication F (equationAugmentation (oldEquations F) b) =
      equationAugmentation (oldEquations F) x
    rw [← oldAugmentation_appendedDifferential F a b, hab]


end ArithCoh.Faltings.RRExtraEquation
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RRExtraEquation.cartierRow_shortExact
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
