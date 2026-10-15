import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.Moduli

/-- Stable reduction type is invariant under geometric curve isomorphism.
The construction of that invariant for stable curves is a separate input. -/
theorem local_type_distinguishes {G X : Type*} [Group G] [MulAction G X]
    (x : X) (hyper : X → Prop) (hx : hyper x)
    (hother : ∀ g : G, g ≠ 1 → ¬hyper (g • x)) :
    ∀ g : G, g • x=x → g=1 := by
  intro g hg
  by_contra hn
  exact hother g hn (hg.symm ▸ hx)

/-- A nonempty contact support disjoint from its translates cannot be fixed.
Applying this to the complete intrinsic contact divisor is the geometric step. -/
theorem contact_support_distinguishes {G X P : Type*} [Group G] [MulAction G X]
    (x : X) (contact : X → Set P) (hne : (contact x).Nonempty)
    (hdisjoint : ∀ g : G, g ≠ 1 → Disjoint (contact x) (contact (g • x))) :
    ∀ g : G, g • x=x → g=1 := by
  intro g hg
  by_contra hn
  obtain ⟨p,hp⟩ := hne
  have hh := Set.disjoint_left.mp (hdisjoint g hn)
  exact hh hp (hg.symm ▸ hp)

/-- The full absolute Galois stabilizer is the kernel of restriction once
no nonidentity relative conjugate fixes the isomorphism class. -/
theorem full_stabilizer_kernel {Γ G X : Type*} [Group Γ] [Group G]
    [MulAction Γ X] [MulAction G X] (r : Γ →* G) (x : X)
    (hfactor : ∀ γ : Γ, γ • x=(r γ) • x)
    (htrivial : ∀ g : G, g • x=x → g=1) :
    MulAction.stabilizer Γ x=r.ker := by
  ext γ
  change γ • x=x ↔ r γ=1
  rw [hfactor]
  exact ⟨htrivial _,fun h => by simp [h]⟩

/-- Actual infinite Galois fixed-field correspondence yields containment in
EVERY field of definition, given its usual invariance under its fixing group. -/
theorem field_of_definition_contains_moduli {k Ω X : Type*}
    [Field k] [Field Ω] [Algebra k Ω] [IsGalois k Ω]
    [MulAction (Ω ≃ₐ[k] Ω) X] (L F : IntermediateField k Ω) (x : X)
    (hmoduli : MulAction.stabilizer (Ω ≃ₐ[k] Ω) x=L.fixingSubgroup)
    (hdefinition : F.fixingSubgroup ≤ MulAction.stabilizer (Ω ≃ₐ[k] Ω) x) : L ≤ F := by
  rw [hmoduli] at hdefinition
  rw [← InfiniteGalois.fixedField_fixingSubgroup L,← InfiniteGalois.fixedField_fixingSubgroup F]
  exact IntermediateField.fixedField_le hdefinition

/-- If equality loci are proper closed subsets with finite fibers, an explicit
finite exception set is obtained by union. Properness and finiteness for the
actual stable moduli maps remain geometric inputs, not conclusions of a gcd. -/
theorem finite_specialization_exceptions {G P K : Type*} [Fintype G]
    (bad : G → Set P) (hfinite : ∀ g, (bad g).Finite) (parameter : P → K) :
    (parameter '' ⋃ g, bad g).Finite :=
  (Set.finite_iUnion hfinite).image parameter
end ArithCoh.Parshin.IntrinsicDescent.Moduli
