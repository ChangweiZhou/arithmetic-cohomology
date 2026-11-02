module

public import RequestProject.PNCohomology.PNH0
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Finsupp.Multiset

/-! Existing Main finite-module endpoint and exactly used prerequisites. Full rank, basis and freeness facade remains untouched and outside this check. -/


@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial ArithCoh.Projective ArithCoh.PN
  ArithCoh.Laurent ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.CechRes

variable {R : Type} [CommRing R]


def H0Idx (N k : ℕ) : Type := {b : Fin (N + 1) → ℕ // ∑ i, b i = k}

instance (N k : ℕ) : Fintype (H0Idx N k) :=
  Fintype.ofEquiv _ (Sym.equivNatSumOfFintype (Fin (N + 1)) k)


def posExpIdx (N k : ℕ) : posExp N (k : ℤ) ≃ H0Idx N k where
  toFun a := ⟨fun i => (a.1 i).toNat, by
    have h1 : ∀ i, (((a.1 i).toNat : ℕ) : ℤ) = a.1 i := fun i => Int.toNat_of_nonneg (a.2.2 i)
    have : ((∑ i, (a.1 i).toNat : ℕ) : ℤ) = k := by
      rw [Nat.cast_sum]; simp only [h1]; exact a.2.1
    exact_mod_cast this⟩
  invFun b := ⟨fun i => (b.1 i : ℤ), by
    refine ⟨?_, fun i => by positivity⟩
    show ∑ i, ((b.1 i : ℕ) : ℤ) = (k : ℤ)
    exact_mod_cast b.2⟩
  left_inv a := Subtype.ext (funext fun i => Int.toNat_of_nonneg (a.2.2 i))
  right_inv b := Subtype.ext (funext fun i => by simp)

instance (N : ℕ) (n : ℤ) : Fintype (TopIdx N n) := Fintype.ofFinite _

lemma module_finite_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M] :
    Module.Finite R M :=
  Module.Finite.of_surjective (0 : (Fin 0 → R) →ₗ[R] M) fun _ =>
    ⟨0, Subsingleton.elim _ _⟩

/-! ### (P1), (P2): `H⁰` -/

/-- `posL R N k ≃ₗ[R] (H0Idx N k →₀ R)`. -/
def posLEquivFinsupp (N k : ℕ) : posL R N (k : ℤ) ≃ₗ[R] (H0Idx N k →₀ R) :=
  (Finsupp.supportedEquivFinsupp (posExp N k)).trans (Finsupp.domLCongr (posExpIdx N k))

lemma posL_toNat {N : ℕ} {n : ℤ} (hn : 0 ≤ n) : posL R N n = posL R N (n.toNat : ℤ) := by
  rw [Int.toNat_of_nonneg hn]

/-- **(P1, monomial basis) `H⁰(ℙᴺ_R, O(n)) ≃ₗ[R] (H0Idx N n →₀ R)`**, for `N > 0`, `n ≥ 0`. -/
def pn_sheafH0_equiv_finsupp : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ) (_hn : 0 ≤ n),
    HR (pnBase R N) (PNTwist R N n) 0 ≃ₗ[R] (H0Idx N n.toNat →₀ R)
  | m + 1, _, n, hn => (h0LinearEquiv m n).trans
      ((LinearEquiv.ofEq _ _ (posL_toNat hn)).trans (posLEquivFinsupp (m + 1) n.toNat))

/-- **(P2) `H⁰(ℙᴺ_R, O(n)) = 0` for `n < 0`** (`N > 0`). -/
theorem pn_sheafH0_subsingleton_neg : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ) (_hn : n < 0),
    Subsingleton (HR (pnBase R N) (PNTwist R N n) 0)
  | m + 1, _, n, hn => by
    haveI := posL_subsingleton (R := R) (N := m + 1) hn
    exact (h0LinearEquiv (R := R) m n).toEquiv.subsingleton

/-! ### (P3), (P6): vanishing -/

/-- **(P3) `H^q(ℙᴺ_R, O(n)) = 0` for `0 < q < N`.** -/
theorem pn_sheafHq_subsingleton_middle {N : ℕ} (n : ℤ) {q : ℕ} (hq0 : 0 < q) (hqN : q < N) :
    Subsingleton (HR (pnBase R N) (PNTwist R N n) q) :=
  pn_Hq_subsingleton_middle n hq0 hqN

/-- **(P6) `H^q(ℙᴺ_R, O(n)) = 0` for `q > N`.** -/
theorem pn_sheafHq_subsingleton_gt_dim {N : ℕ} (n : ℤ) {q : ℕ} (hq : N < q) :
    Subsingleton (HR (pnBase R N) (PNTwist R N n) q) :=
  pn_Hq_subsingleton_gt_dim n hq

/-! ### (P4), (P5): the top degree -/

/-- **(P4) `H^N(ℙᴺ_R, O(n)) ≃ₗ[R] (TopIdx N n →₀ R)`** for `N > 0`. -/
def pn_sheafHN_equiv : ∀ {N : ℕ} (_hN : 0 < N) (n : ℤ),
    HR (pnBase R N) (PNTwist R N n) N ≃ₗ[R] (TopIdx N n →₀ R)
  | m + 1, _, n => (topLinearEquiv m n).trans (topLEquiv R (m + 1) n)

/-- **(P7) Every `H^q(ℙᴺ_R, O(n))` is a finite `R`-module** (`N > 0`, no Noetherian hypothesis). -/
theorem pn_sheafHq_finite {N : ℕ} (hN : 0 < N) (n : ℤ) (q : ℕ) :
    Module.Finite R (HR (pnBase R N) (PNTwist R N n) q) := by
  rcases Nat.lt_trichotomy q N with hq | rfl | hq
  · rcases Nat.eq_zero_or_pos q with rfl | hq0
    · by_cases hn : 0 ≤ n
      · exact Module.Finite.equiv (pn_sheafH0_equiv_finsupp (R := R) hN n hn).symm
      · haveI := pn_sheafH0_subsingleton_neg (R := R) hN n (by omega)
        exact module_finite_of_subsingleton _
    · haveI := pn_sheafHq_subsingleton_middle (R := R) n hq0 hq
      exact module_finite_of_subsingleton _
  · exact Module.Finite.equiv (pn_sheafHN_equiv (R := R) hN n).symm
  · haveI := pn_sheafHq_subsingleton_gt_dim (R := R) n hq
    exact module_finite_of_subsingleton _


end ArithCoh.PNCoh
