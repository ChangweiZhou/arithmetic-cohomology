module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.LocalPrincipalMaximalIdeal
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.LocalRing.Quotient

/-! SOURCE ONLY. Exact next prime-ideal quotient/Nakayama local cut.
No actual surface regularity, dimension, prime stalk or Cartier claim. -/
@[expose] public noncomputable section
set_option autoImplicit false
open IsLocalRing
namespace ArithCoh.Faltings.Calculus
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Actual prime-ideal cyclicity descends from the literal quotient and lifts
by Nakayama. No free-module/depth hypothesis is introduced. -/
theorem local_prime_principal_of_quotient_principal
    (P : Ideal A) [P.IsPrime] (x : A) (hxm : x ∈ maximalIdeal A)
    (hxP : x ∉ P) [IsPrincipalIdealRing (A ⧸ Ideal.span {x})] : P.IsPrincipal := by
  classical
  let q : A →+* A ⧸ Ideal.span {x} := Ideal.Quotient.mk _
  let J : Ideal (A ⧸ Ideal.span {x}) := P.map q
  let g := Submodule.IsPrincipal.generator J
  obtain ⟨p, hp, hpg⟩ :=
    (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).mp
      (Submodule.IsPrincipal.generator_mem J)
  have hgen : J = Ideal.span {q p} := by
    rw [hpg]
    exact (Submodule.IsPrincipal.span_singleton_generator J).symm
  have hstep : P ≤ Ideal.span {p} ⊔ maximalIdeal A • P := by
    intro a ha
    have hqa : q a ∈ J := Ideal.mem_map_of_mem q ha
    rw [hgen, Ideal.mem_span_singleton] at hqa
    obtain ⟨b, hb⟩ := hqa
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective b
    have hdiff : a - p * c ∈ Ideal.span {x} := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q (a - p * c) = 0
      rw [map_sub, map_mul, hc, hb, sub_self]
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hdiff
    have hxd : x * d ∈ P := by
      rw [← hd]
      exact P.sub_mem ha (P.mul_mem_right _ hp)
    have hdP : d ∈ P := ((inferInstance : P.IsPrime).mem_or_mem hxd).resolve_left hxP
    have hsum : a = p * c + x * d := by rw [← hd]; ring
    rw [hsum]
    apply Ideal.add_mem
    · exact (show Ideal.span {p} ≤ Ideal.span {p} ⊔ maximalIdeal A • P from le_sup_left)
        (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
    · apply (show maximalIdeal A • P ≤ Ideal.span {p} ⊔ maximalIdeal A • P from le_sup_right)
      rw [Ideal.smul_eq_mul]
      exact Ideal.mul_mem_mul hxm hdP
  have hle : P ≤ Ideal.span {p} :=
    Submodule.le_of_le_smul_of_le_jacobson_bot
      (IsNoetherian.noetherian P) (maximalIdeal_le_jacobson ⊥) hstep
  exact ⟨p, le_antisymm hle (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp))⟩

/-- The exact dimension-two local algebra cut: one of two genuine maximal-
ideal generators lies outside the original height-one prime. -/
theorem local_prime_principal_of_two_maximal_generators
    (P : Ideal A) [P.IsPrime] (x y : A)
    (hm : maximalIdeal A = Ideal.span ({x, y} : Set A)) (hxP : x ∉ P) :
    P.IsPrincipal := by
  have hxm : x ∈ maximalIdeal A := by rw [hm]; exact Ideal.subset_span (by simp)
  let Q := A ⧸ Ideal.span {x}
  let q : A →+* Q := Ideal.Quotient.mk _
  have hproper : Ideal.span ({x} : Set A) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))
  letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hproper
  letI : IsLocalRing Q := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  letI : IsNoetherianRing Q := isNoetherianRing_of_surjective A Q q Ideal.Quotient.mk_surjective
  letI : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal A).map q = maximalIdeal Q := by
    apply IsLocalRing.eq_maximalIdeal
    apply Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    change RingHom.ker (Ideal.Quotient.mk (Ideal.span {x})) ≤ maximalIdeal A
    rw [Ideal.mk_ker]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  have hmax : maximalIdeal Q = Ideal.span {q y} := by
    rw [← hmap, hm, Ideal.map_span]
    have hqx : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    simp only [Set.image_insert_eq, Set.image_singleton, hqx, Ideal.span_insert_zero]
  letI : IsPrincipalIdealRing Q :=
    local_principalIdealRing_of_maximalIdeal_principal ⟨q y, hmax⟩
  exact local_prime_principal_of_quotient_principal P x hxm hxP

end ArithCoh.Faltings.Calculus
