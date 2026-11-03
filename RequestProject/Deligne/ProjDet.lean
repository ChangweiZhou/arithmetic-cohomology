import RequestProject.Deligne.ExteriorBaseChange
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.LocalRing.Module

/-!
# The determinant of a finite projective module of constant rank

Deligne §1.1 (D1), over an arbitrary commutative ring `R`. Let `P` be finite projective of constant
rank `n` (`HasRank P n`: `rank_p P = n` at every prime `p`).
* `exteriorPower_projective`: `⋀^k P` is finite projective.
* `hasRank_exteriorPower`: `⋀^k P` has constant rank `C(n, k)`. The proof localizes at each prime
  and uses `extBCEquiv`; there `P_p` is free.
* `subsingleton_exteriorPower_of_lt`: `⋀^k P = 0` for `k > n`.
* `hasRank_det`: `det P := ⋀^n P` is a line, i.e. finite projective of constant rank one.
-/

noncomputable section

open TensorProduct exteriorPower Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R] (P : Type*) [AddCommGroup P] [Module R P]

/-- `P` has constant rank `n`. -/
def HasRank (n : ℕ) : Prop := ∀ p : PrimeSpectrum R, rankAtStalk (R := R) P p = n

/-- `⋀^k P` is finite projective when `P` is. -/
instance exteriorPower_projective [Module.Finite R P] [Module.Projective R P] (k : ℕ) :
    Module.Projective R (⋀[R]^k P) := by
  obtain ⟨r, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R P
  apply Module.Projective.of_split (exteriorPower.map k g) (exteriorPower.map k f)
  rw [← exteriorPower.map_comp, hfg, exteriorPower.map_id]

/-- The determinant `det P = ⋀^n P`. -/
abbrev det (n : ℕ) := ⋀[R]^n P

variable [Module.Finite R P] [Module.Projective R P]

attribute [local instance] free_of_flat_of_isLocalRing

/-- **The exterior powers of a module of constant rank `n` have constant rank `C(n, k)`.** -/
theorem hasRank_exteriorPower {n : ℕ} (hP : HasRank (R := R) P n) (k : ℕ) :
    HasRank (R := R) (⋀[R]^k P) (n.choose k) := by
  intro p
  set S := Localization.AtPrime p.asIdeal
  rw [rankAtStalk_eq_finrank_tensorProduct,
    LinearEquiv.finrank_eq (extBCEquiv (R := R) S k (M := P)), exteriorPower.finrank_eq,
    ← rankAtStalk_eq_finrank_tensorProduct, hP p]

/-- **`⋀^k P = 0` for `k > rank P`.** -/
theorem subsingleton_exteriorPower_of_lt {n : ℕ} (hP : HasRank (R := R) P n) {k : ℕ} (hk : n < k) :
    Subsingleton (⋀[R]^k P) := by
  rw [← rankAtStalk_eq_zero_iff_subsingleton (R := R)]
  funext p
  rw [hasRank_exteriorPower P hP k p, Nat.choose_eq_zero_of_lt hk, Pi.zero_apply]

/-- **`det P` is a line**: finite projective of constant rank `1`. -/
theorem hasRank_det {n : ℕ} (hP : HasRank (R := R) P n) : HasRank (R := R) (det (R := R) P n) 1 := by
  intro p
  rw [hasRank_exteriorPower P hP n p, Nat.choose_self]

end ArithCoh.Deligne
