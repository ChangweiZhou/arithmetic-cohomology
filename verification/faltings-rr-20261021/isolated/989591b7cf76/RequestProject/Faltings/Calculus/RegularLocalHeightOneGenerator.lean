module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Faltings.Calculus.LocalTwoGeneratorPrime
public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.Data.Set.Card

/-!
SOURCE ONLY. Standard local regularity is expressed by its actual defining
maximal-ideal generator-count equality. No IsPrincipal/Cartier/line frame
hypothesis is supplied. The original surface must still provide this equality,
the local dimension bound and its actual component ideal's height-one status.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open IsLocalRing
namespace ArithCoh.Faltings.Calculus
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Height-one primes are principal under genuine regular local dimension≤2
hypotheses, by the already checked quotient/Nakayama chain. -/
theorem local_heightOne_principal_of_regular_dim_le_two
    (hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A)
    (hdim : ringKrullDim A ≤ 2)
    (P : Ideal A) [P.IsPrime] (hheight : P.height = 1) : P.IsPrincipal := by
  classical
  have hnle : (maximalIdeal A).spanFinrank ≤ 2 := by
    rw [← hregular] at hdim
    exact_mod_cast hdim
  have hnge : 1 ≤ (maximalIdeal A).spanFinrank := by
    have h := Ideal.height_le_ringKrullDim_of_ne_top (inferInstance : P.IsPrime).ne_top
    rw [hheight, ← hregular] at h
    exact_mod_cast h
  obtain ⟨s, hs, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_set_encard_eq_spanFinrank
  have hn : (maximalIdeal A).spanFinrank = 1 ∨ (maximalIdeal A).spanFinrank = 2 := by omega
  rcases hn with hn | hn
  · have hs1 : s.encard = 1 := by simpa only [hn, Nat.cast_one] using hs
    obtain ⟨t, rfl⟩ := Set.encard_eq_one.mp hs1
    have hm : maximalIdeal A = Ideal.span {t} := hspan.symm
    letI : IsPrincipalIdealRing A :=
      local_principalIdealRing_of_maximalIdeal_principal ⟨t, hm⟩
    infer_instance
  · have hs2 : s.encard = 2 := by simpa only [hn] using hs
    obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.mp hs2
    have hm : maximalIdeal A = Ideal.span {x, y} := hspan.symm
    have hPm : P ≠ maximalIdeal A := by
      intro heq
      have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
      rw [← heq, hheight, ← hregular, hn] at h
      norm_num at h
    by_cases hxP : x ∈ P
    · have hyP : y ∉ P := by
        intro hy
        apply hPm
        apply le_antisymm (le_maximalIdeal (inferInstance : P.IsPrime).ne_top)
        rw [hm, Ideal.span_le]
        intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · exact hxP
        · have hz' : z = y := Set.mem_singleton_iff.mp hz
          simpa only [hz'] using hy
      apply local_prime_principal_of_two_maximal_generators P y x _ hyP
      simpa only [Ideal.span_pair_comm] using hm
    · exact local_prime_principal_of_two_maximal_generators P x y hm hxP

/-- On the original integral model's domain stalk, the true principal
height-one ideal has a nonzero, hence nonzerodivisor, generator. -/
theorem local_heightOne_regularGenerator_of_regular_dim_le_two [IsDomain A]
    (hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A)
    (hdim : ringKrullDim A ≤ 2)
    (P : Ideal A) [P.IsPrime] (hheight : P.height = 1) :
    ∃ t : A, P = Ideal.span {t} ∧ t ≠ 0 ∧ IsSMulRegular A t := by
  obtain ⟨t, ht⟩ := local_heightOne_principal_of_regular_dim_le_two hregular hdim P hheight
  change P = Ideal.span {t} at ht
  have ht0 : t ≠ 0 := by
    intro heq
    have hP : P = ⊥ := by simpa only [heq, Ideal.span_singleton_zero] using ht
    rw [hP, Ideal.height_bot] at hheight
    norm_num at hheight
  refine ⟨t, ht, ht0, ?_⟩
  intro a b hab
  exact mul_left_cancel₀ ht0 (by simpa only [smul_eq_mul] using hab)

end ArithCoh.Faltings.Calculus
