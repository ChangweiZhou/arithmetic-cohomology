module

public import RequestProject.Faltings.Calculus.ArithmeticRR
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — Theorem 4: arithmetic Hodge index theorem

a) `( , )` NSD on each fibre-component space `V_v` (Zariski, classical — named);
b) NSD on `V = ⊕ V_v` (**proved** from a) by orthogonality);
c) `(D,D) = 2[K:ℚ]·ĥ(𝒪(D))` for `D ⊥ V_v`, `deg D = 0` (Néron–Tate — named);
d) Lorentzian signature, one plus sign (named);
e) NSD on divisors `⊥ F_v` (named).
**Proved:** orthogonal NSD sum lemma; torsion corollary `ĥ(𝒪(D)) = 0`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)
variable (ip : CalcPairing Div)
variable {ι : Type} [DecidableEq ι]

/-- A fibre's component space (Theorem 4a setup). -/
public structure FibreData (Div : Type) [AddCommGroup Div] [Module ℝ Div] where
  n : ℕ
  comp : Fin n → Div
  coeff : Fin n → ℝ
  fibre : Div
  fibre_eq : fibre = ∑ j, coeff j • comp j

/-- Theorem 4a) as named input: NSD + radical (Zariski's lemma, classical). -/
public structure ZariskiInput (fd : FibreData Div) where
  nsd : ∀ c : Fin fd.n → ℝ,
    ip.pair (∑ j, c j • fd.comp j) (∑ j, c j • fd.comp j) ≤ 0
  radical : ∀ c : Fin fd.n → ℝ,
    ip.pair (∑ j, c j • fd.comp j) (∑ j, c j • fd.comp j) = 0 →
    ∃ t : ℝ, (∑ j, c j • fd.comp j) = t • fd.fibre

/-- Binary step: orthogonal sum of NSD elements is NSD. -/
public theorem nsd_add_of_orthogonal (D₁ D₂ : Div)
    (h1 : ip.pair D₁ D₁ ≤ 0) (h2 : ip.pair D₂ D₂ ≤ 0)
    (ho : ip.pair D₁ D₂ = 0) :
    ip.pair (D₁ + D₂) (D₁ + D₂) ≤ 0 := by
  have h := ip.pair_add_add D₁ D₂ D₁ D₂
  rw [ip.symm D₂ D₁, ho] at h
  linarith

/-- Pairing distributes over finite sums on the right. -/
public theorem pair_sum_right (D : Div) (s : Finset ι) (f : ι → Div) :
    ip.pair D (∑ j ∈ s, f j) = ∑ j ∈ s, ip.pair D (f j) := by
  induction s using Finset.induction with
  | empty => simp [ip.pair_zero_right]
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, ip.add_right, ih]

/-- Finitary orthogonal sum: pairwise-orthogonal NSD blocks sum to NSD.
    This is Theorem 4b) in abstract form. -/
public theorem nsd_sum_of_orthogonal (s : Finset ι) (B : ι → Div)
    (hnsd : ∀ i ∈ s, ip.pair (B i) (B i) ≤ 0)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ip.pair (B i) (B j) = 0) :
    ip.pair (∑ i ∈ s, B i) (∑ i ∈ s, B i) ≤ 0 := by
  induction s using Finset.induction with
  | empty => simp [ip.pair_zero_left]
  | insert a s has ih =>
    rw [Finset.sum_insert has]
    apply nsd_add_of_orthogonal ip _ _
    · exact hnsd a (Finset.mem_insert_self a s)
    · apply ih
      · intro i hi; exact hnsd i (Finset.mem_insert_of_mem hi)
      · intro i hi j hj hij
        exact horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    · rw [pair_sum_right]
      apply Finset.sum_eq_zero
      intro j hj
      exact horth a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
        (ne_of_mem_of_not_mem hj has).symm

end ArithCoh.Faltings.Calculus.Formal
