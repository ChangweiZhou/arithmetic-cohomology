module

public import RequestProject.SerreLambda.RegularSequenceComplex

/-!
# Exactness of the finite equation complex

The proof uses precisely the successive non-zero-divisor condition extracted
from Mathlib's weak regularity. The augmentation is the actual quotient by the
equation ideal; the top term is not an unspecified kernel or infinite tail.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

variable (B : Type*) [CommRing B]

/-- The degree-zero term is canonically the ambient ring. -/
def equationZeroEquiv : ∀ n, EquationTerm B n 0 ≃ₗ[B] B
  | 0 => LinearEquiv.refl B B
  | n + 1 => equationZeroEquiv n

variable {B}

/-- The first boundary, expressed in the ambient ring. -/
def equationBoundary {n : ℕ} (f : Fin n → B) : EquationTerm B n 1 →ₗ[B] B :=
  (equationZeroEquiv B n).toLinearMap.comp (equationDifferential f 0)

@[simp] theorem equationBoundary_succ {n : ℕ} (f : Fin (n + 1) → B)
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) :
    equationBoundary f (x, y) = equationBoundary (fun j => f j.castSucc) x +
      f (Fin.last n) * equationZeroEquiv B n y := by
  change equationZeroEquiv B n
      (equationDifferential (fun j => f j.castSucc) 0 x + f (Fin.last n) • y) = _
  rw [map_add, map_smul]
  rfl

/-- The image of the first boundary is exactly the ideal of actual equations. -/
theorem equationBoundary_mem_iff : ∀ {n} (f : Fin n → B) (b : B),
    (∃ x, equationBoundary f x = b) ↔ b ∈ Ideal.span (Set.range f) := by
  intro n
  induction n with
  | zero =>
    intro f b
    have hf : Set.range f = ∅ := by ext x; simp
    simp [hf, equationBoundary, equationDifferential, equationZeroEquiv, eq_comm]
  | succ n ih =>
    intro f b
    rw [span_range_succ]
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      rw [equationBoundary_succ]
      apply Submodule.add_mem_sup
      · exact (ih _ _).mp ⟨x, rfl⟩
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · intro hb
      obtain ⟨a, ha, b', hb', hab⟩ := Submodule.mem_sup.mp hb
      obtain ⟨x, hx⟩ := (ih _ _).mpr ha
      obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hb'
      refine ⟨(x, (equationZeroEquiv B n).symm y), ?_⟩
      rw [equationBoundary_succ, hx, LinearEquiv.apply_symm_apply]
      rw [mul_comm, ← smul_eq_mul, hy, hab]

theorem equationBoundary_range {n : ℕ} (f : Fin n → B) :
    LinearMap.range (equationBoundary f) = Ideal.span (Set.range f) := by
  ext b
  exact equationBoundary_mem_iff f b

@[simp] theorem equationBoundary_differential {n : ℕ} (f : Fin n → B)
    (x : EquationTerm B n 2) : equationBoundary f (equationDifferential f 1 x) = 0 := by
  simp [equationBoundary, equationDifferential_squared]

/-- Positive-degree exactness, proved by eliminating the final summand. -/
theorem equationDifferential_exact : ∀ {n} (f : Fin n → B),
    RegularEquationFamily n f → ∀ q (z : EquationTerm B n (q + 1)),
      equationDifferential f q z = 0 →
      ∃ w, equationDifferential f (q + 1) w = z := by
  intro n
  induction n with
  | zero =>
    intro f hf q z hz
    letI := equationTerm_subsingleton B 0 (q + 1) (Nat.zero_lt_succ q)
    exact ⟨0, Subsingleton.elim _ _⟩
  | succ n ih =>
    intro f hf q z hz
    rcases z with ⟨x, y⟩
    let g : Fin n → B := fun j => f j.castSucc
    have hg : RegularEquationFamily n g := hf.1
    have hx : equationDifferential g q x + f (Fin.last n) • y = 0 := by
      cases q with
      | zero => exact hz
      | succ q => exact congrArg Prod.fst hz
    have hy : ∃ w, equationDifferential g q w = y := by
      cases q with
      | zero =>
        have hyI : equationZeroEquiv B n y ∈ Ideal.span (Set.range g) := by
          apply hf.2
          have hh : equationBoundary g x + f (Fin.last n) * equationZeroEquiv B n y = 0 := by
            have h := congrArg (equationZeroEquiv B n) hx
            simpa [equationBoundary, map_add, map_smul, smul_eq_mul] using h
          have hm : equationBoundary g x ∈ Ideal.span (Set.range g) :=
            (equationBoundary_mem_iff g _).mp ⟨x, rfl⟩
          rw [mul_comm, eq_neg_of_add_eq_zero_right hh]
          exact (Ideal.span (Set.range g)).neg_mem hm
        obtain ⟨w, hw⟩ := (equationBoundary_mem_iff g _).mpr hyI
        exact ⟨w, (equationZeroEquiv B n).injective hw⟩
      | succ q =>
        apply ih g hg q y
        have h := congrArg Prod.snd hz
        simpa using h
    obtain ⟨w, hw⟩ := hy
    have hcycle : equationDifferential g q (x + f (Fin.last n) • w) = 0 := by
      rw [map_add, map_smul, hw]
      exact hx
    obtain ⟨v, hv⟩ := ih g hg q (x + f (Fin.last n) • w) hcycle
    refine ⟨(v, -w), ?_⟩
    change (equationDifferential g (q + 1) v + f (Fin.last n) • (-w),
      -equationDifferential g q (-w)) = (x, y)
    simp only [map_neg, smul_neg, hv, hw, neg_neg, add_neg_cancel_right]

/-- The quotient augmentation uses the generated ideal, without any assumed
exactness or cohomological comparison. -/
def equationAugmentation {n : ℕ} (f : Fin n → B) :
    EquationTerm B n 0 →ₗ[B] B ⧸ Ideal.span (Set.range f) :=
  (Ideal.span (Set.range f)).mkQ.comp (equationZeroEquiv B n).toLinearMap

theorem equationAugmentation_surjective {n : ℕ} (f : Fin n → B) :
    Function.Surjective (equationAugmentation f) :=
  (Submodule.mkQ_surjective _).comp (equationZeroEquiv B n).surjective

theorem equationAugmentation_exact {n : ℕ} (f : Fin n → B)
    (x : EquationTerm B n 0) :
    equationAugmentation f x = 0 ↔ ∃ y, equationDifferential f 0 y = x := by
  change (Ideal.span (Set.range f)).mkQ (equationZeroEquiv B n x) = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← equationBoundary_mem_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, (equationZeroEquiv B n).injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩

/-- In particular, exactness applies to Mathlib's actual weakly regular list. -/
theorem weaklyRegular_equationDifferential_exact (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs) (q : ℕ)
    (z : EquationTerm B rs.length (q + 1))
    (hz : equationDifferential rs.get q z = 0) :
    ∃ w, equationDifferential rs.get (q + 1) w = z :=
  equationDifferential_exact rs.get
    (regularEquationFamily_of_isWeaklyRegular rs.get (by simpa using h)) q z hz

end ArithCoh.SerreLambda
