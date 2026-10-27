import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Order
import Mathlib.Tactic.Linarith

/-!
# Gate A: algebraic kernels for the elliptic finite-étale bridge

Only the purely algebraic steps of the bridge are checked here:

* Task 1 (Galois part).  `K ⊆ L ⊆ Ω` fields with `Ω/K` Galois (possibly infinite),
  and `M` an arbitrary subgroup of `Aut(L/K)`.  The group
  `H = {σ ∈ Gal(Ω/K) | σ|_L ∈ M}` contains `Gal(Ω/L)`; its restriction homomorphism to
  `Aut(L/K)` has range exactly `M` and kernel exactly `Gal(Ω/L)`; and `Ω^H = L^M`.
* Task 3/2 (numerical part of Riemann–Hurwitz).  If both genera are `1`, an effective
  ramification divisor of total degree `0` vanishes; and an étale quotient of a genus-one
  curve by a nontrivial finite group has genus one.
* Task 5.  For `R → S` with `S` integrally closed with fraction field `Ls`, the integral
  closure `B` of `R` in `Ls` has a unique map `B → S` over `Ls`; it is an `R`-algebra map
  (so it restricts to `β` on `R`), and every evaluator `e : S → A` gives a single marked
  evaluator on `B` extending `e ∘ β`.

The geometry (curves, normalization, Riemann–Hurwitz itself, étaleness) is not formalized.
-/

noncomputable section

namespace GateAKernels.EllipticCoverBridge

/-! ## Task 1: the fixed field of `H` is `L^M` -/

section FixedField

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] [Algebra L Ω]

/-- `σ` restricts on `L` to `τ`. -/
def Restricts (σ : Ω ≃ₐ[K] Ω) (τ : L ≃ₐ[K] L) : Prop :=
  ∀ x : L, σ (algebraMap L Ω x) = algebraMap L Ω (τ x)

lemma Restricts.unique {σ : Ω ≃ₐ[K] Ω} {τ τ' : L ≃ₐ[K] L}
    (h : Restricts σ τ) (h' : Restricts σ τ') : τ = τ' := by
  ext x
  exact (algebraMap L Ω).injective ((h x).symm.trans (h' x))

lemma Restricts.mul {σ σ' : Ω ≃ₐ[K] Ω} {τ τ' : L ≃ₐ[K] L}
    (h : Restricts σ τ) (h' : Restricts σ' τ') : Restricts (σ * σ') (τ * τ') := by
  intro x
  simp only [AlgEquiv.mul_apply, h' x, h (τ' x)]

lemma Restricts.inv {σ : Ω ≃ₐ[K] Ω} {τ : L ≃ₐ[K] L}
    (h : Restricts σ τ) : Restricts σ⁻¹ τ⁻¹ := by
  intro x
  have := h (τ⁻¹ x)
  rw [show τ (τ⁻¹ x) = x from by simp] at this
  rw [← this]
  simp

lemma Restricts.one : Restricts (1 : Ω ≃ₐ[K] Ω) (1 : L ≃ₐ[K] L) := fun _ => rfl

variable [IsScalarTower K L Ω]

variable (K L Ω) in
/-- The literal group `H`: automorphisms of `Ω` over `K` whose restriction to `L`
lies in `M`. -/
def liftGroup (M : Subgroup (L ≃ₐ[K] L)) : Subgroup (Ω ≃ₐ[K] Ω) where
  carrier := {σ | ∃ τ ∈ M, Restricts σ τ}
  mul_mem' := by
    rintro σ σ' ⟨τ, hτ, h⟩ ⟨τ', hτ', h'⟩
    exact ⟨τ * τ', M.mul_mem hτ hτ', h.mul h'⟩
  one_mem' := ⟨1, M.one_mem, Restricts.one⟩
  inv_mem' := by
    rintro σ ⟨τ, hτ, h⟩
    exact ⟨τ⁻¹, M.inv_mem hτ, h.inv⟩

variable (K L Ω) in
/-- `Gal(Ω/L)`, the automorphisms of `Ω` over `K` fixing `L` pointwise. -/
def fixingL : Subgroup (Ω ≃ₐ[K] Ω) :=
  (IsScalarTower.toAlgHom K L Ω).fieldRange.fixingSubgroup

lemma mem_fixingL_iff (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ fixingL K L Ω ↔ Restricts σ (1 : L ≃ₐ[K] L) := by
  constructor
  · intro h x
    exact h ⟨algebraMap L Ω x, ⟨x, rfl⟩⟩
  · rintro h ⟨_, ⟨x, rfl⟩⟩
    exact h x

/-- `Gal(Ω/L) ≤ H`. -/
lemma fixingL_le_liftGroup (M : Subgroup (L ≃ₐ[K] L)) :
    fixingL K L Ω ≤ liftGroup K L Ω M := fun σ hσ =>
  ⟨1, M.one_mem, (mem_fixingL_iff σ).1 hσ⟩

/-- Every `τ ∈ M` extends to an element of `H` (uses only normality of `Ω/K`). -/
lemma exists_extension [Normal K Ω] (τ : L ≃ₐ[K] L) :
    ∃ σ : Ω ≃ₐ[K] Ω, Restricts σ τ :=
  ⟨τ.liftNormal Ω, fun x => τ.liftNormal_commutes Ω x⟩

/-- The restriction homomorphism `H → Aut(L/K)`. -/
noncomputable def restrictHom (M : Subgroup (L ≃ₐ[K] L)) :
    liftGroup K L Ω M →* (L ≃ₐ[K] L) where
  toFun σ := Classical.choose σ.2
  map_one' := (Classical.choose_spec (liftGroup K L Ω M).one_mem).2.unique Restricts.one
  map_mul' σ σ' :=
    (Classical.choose_spec (σ * σ').2).2.unique
      ((Classical.choose_spec σ.2).2.mul (Classical.choose_spec σ'.2).2)

omit [IsScalarTower K L Ω] in
lemma restrictHom_spec (M : Subgroup (L ≃ₐ[K] L)) (σ : liftGroup K L Ω M) :
    Restricts (σ : Ω ≃ₐ[K] Ω) (restrictHom M σ) :=
  (Classical.choose_spec σ.2).2

omit [IsScalarTower K L Ω] in
lemma restrictHom_eq_iff (M : Subgroup (L ≃ₐ[K] L)) (σ : liftGroup K L Ω M)
    (τ : L ≃ₐ[K] L) : restrictHom M σ = τ ↔ Restricts (σ : Ω ≃ₐ[K] Ω) τ :=
  ⟨fun h => h ▸ restrictHom_spec M σ, fun h => (restrictHom_spec M σ).unique h⟩

/-- The restriction group of `H` is exactly `M`. -/
theorem restrictHom_range [Normal K Ω] (M : Subgroup (L ≃ₐ[K] L)) :
    (restrictHom (Ω := Ω) M).range = M := by
  ext τ
  constructor
  · rintro ⟨σ, rfl⟩
    have := (Classical.choose_spec σ.2).1
    exact this
  · intro hτ
    obtain ⟨σ, hσ⟩ := exists_extension (Ω := Ω) τ
    exact ⟨⟨σ, τ, hτ, hσ⟩, (restrictHom_eq_iff M _ τ).2 hσ⟩

/-- The kernel of the restriction map is exactly `Gal(Ω/L)`. -/
theorem restrictHom_ker (M : Subgroup (L ≃ₐ[K] L)) (σ : liftGroup K L Ω M) :
    σ ∈ (restrictHom M).ker ↔ (σ : Ω ≃ₐ[K] Ω) ∈ fixingL K L Ω := by
  rw [MonoidHom.mem_ker, restrictHom_eq_iff, mem_fixingL_iff]

/-- **Fixed field of `H`.** For `Ω/K` Galois (infinite allowed), `z ∈ Ω` is fixed by every
element of `H` iff `z` comes from an element of `L` fixed by `M`. -/
theorem mem_fixed_liftGroup_iff [IsGalois K Ω] (M : Subgroup (L ≃ₐ[K] L)) (z : Ω) :
    (∀ σ ∈ liftGroup K L Ω M, σ z = z) ↔
      ∃ x : L, algebraMap L Ω x = z ∧ ∀ τ ∈ M, τ x = x := by
  constructor
  · intro hz
    have hzL : z ∈ IntermediateField.fixedField (fixingL K L Ω) :=
      (IntermediateField.mem_fixedField_iff _ _).2 fun σ hσ =>
        hz σ (fixingL_le_liftGroup M hσ)
    rw [fixingL, InfiniteGalois.fixedField_fixingSubgroup] at hzL
    obtain ⟨x, rfl⟩ := hzL
    refine ⟨x, rfl, fun τ hτ => ?_⟩
    obtain ⟨σ, hσ⟩ := exists_extension (Ω := Ω) τ
    apply (algebraMap L Ω).injective
    rw [← hσ x]
    exact hz σ ⟨τ, hτ, hσ⟩
  · rintro ⟨x, rfl, hx⟩ σ ⟨τ, hτ, hσ⟩
    rw [hσ x, hx τ hτ]

/-- **`Ω^H = L^M`** as intermediate fields of `Ω/K`. -/
theorem fixedField_liftGroup [IsGalois K Ω] (M : Subgroup (L ≃ₐ[K] L)) :
    IntermediateField.fixedField (liftGroup K L Ω M) =
      (IntermediateField.fixedField M).map (IsScalarTower.toAlgHom K L Ω) := by
  ext z
  rw [IntermediateField.mem_fixedField_iff, mem_fixed_liftGroup_iff]
  constructor
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, (IntermediateField.mem_fixedField_iff _ _).1 hx⟩

end FixedField

/-! ## Numerical Riemann–Hurwitz steps -/

section RiemannHurwitz

/-- Riemann–Hurwitz with `g(C) = g(X) = 1`: `2·1-2 = n(2·1-2) + deg Ram`, and an effective
divisor of degree `0` is zero. -/
theorem ramification_eq_zero {ι : Type*} (n : ℤ) (ram : ι →₀ ℕ)
    (hRH : (2 * 1 - 2 : ℤ) = n * (2 * 1 - 2) + ((ram.sum fun _ m => m : ℕ) : ℤ)) :
    ram = 0 := by
  have h0 : (ram.sum fun _ m => m) = 0 := by omega
  ext i
  by_contra hi
  have hle : ram i ≤ ram.sum fun _ m => m := by
    classical
    have hi' : i ∈ ram.support := Finsupp.mem_support_iff.2 hi
    exact Finset.single_le_sum (f := fun j => ram j) (fun _ _ => Nat.zero_le _) hi'
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
  omega

/-- Étale Riemann–Hurwitz for `E → X` of degree `n ≥ 1` with `g(E) = 1`: `g(X) = 1`. -/
theorem genus_quotient_eq_one (n gX : ℤ) (hn : 1 ≤ n)
    (hRH : (2 * 1 - 2 : ℤ) = n * (2 * gX - 2)) : gX = 1 := by
  have : n * (2 * gX - 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> omega

end RiemannHurwitz

/-! ## Task 5: the canonical map `B → S` and the marked evaluators -/

section CanonicalMap

variable (R S Ls : Type*) [CommRing R] [CommRing S] [Field Ls]
  [Algebra R S] [Algebra S Ls] [Algebra R Ls] [IsScalarTower R S Ls]
  [IsFractionRing S Ls] [IsIntegrallyClosed S]

/-- `B` = integral closure of `R` in `Ls` (with `R → Ls` the composite `R →β S → Ls = ψ`). -/
abbrev B := integralClosure R Ls

lemma exists_preimage (b : B R Ls) : ∃ s : S, algebraMap S Ls s = b :=
  IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_top (A := S) b.2)

/-- The canonical map `B → S`: `b` goes to the unique element of `S` with the same image
in `Ls`. -/
noncomputable def toS : B R Ls →ₐ[R] S where
  toFun b := Classical.choose (exists_preimage R S Ls b)
  map_one' := by
    apply IsFractionRing.injective S Ls
    rw [Classical.choose_spec (exists_preimage R S Ls 1)]; simp
  map_mul' b b' := by
    apply IsFractionRing.injective S Ls
    rw [map_mul, Classical.choose_spec (exists_preimage R S Ls _),
      Classical.choose_spec (exists_preimage R S Ls b),
      Classical.choose_spec (exists_preimage R S Ls b')]; simp
  map_zero' := by
    apply IsFractionRing.injective S Ls
    rw [Classical.choose_spec (exists_preimage R S Ls 0)]; simp
  map_add' b b' := by
    apply IsFractionRing.injective S Ls
    rw [map_add, Classical.choose_spec (exists_preimage R S Ls _),
      Classical.choose_spec (exists_preimage R S Ls b),
      Classical.choose_spec (exists_preimage R S Ls b')]; simp
  commutes' r := by
    apply IsFractionRing.injective S Ls
    rw [Classical.choose_spec (exists_preimage R S Ls _),
      ← IsScalarTower.algebraMap_apply]
    rfl

/-- `B → S → Ls` is the inclusion `B ⊆ Ls`. -/
@[simp] theorem algebraMap_toS (b : B R Ls) : algebraMap S Ls (toS R S Ls b) = b :=
  Classical.choose_spec (exists_preimage R S Ls b)

/-- On `R`, the canonical map is exactly `β`. -/
theorem toS_algebraMap (r : R) : toS R S Ls (algebraMap R (B R Ls) r) = algebraMap R S r :=
  (toS R S Ls).commutes r

theorem toS_injective : Function.Injective (toS R S Ls) := fun b b' h => by
  apply Subtype.ext
  rw [← algebraMap_toS R S Ls b, ← algebraMap_toS R S Ls b', h]

/-- Uniqueness: any ring map `B → S` compatible with the inclusions into `Ls` is `toS`. -/
theorem toS_unique (g : B R Ls →+* S) (hg : ∀ b, algebraMap S Ls (g b) = b) :
    g = (toS R S Ls : B R Ls →+* S) := by
  ext b
  apply IsFractionRing.injective S Ls
  rw [hg]; exact (algebraMap_toS R S Ls b).symm

/-- The marked evaluator on `B` attached to an evaluator `e : S → A` (same `toS` for every
label). -/
noncomputable def markedEval {A : Type*} [CommRing A] (e : S →+* A) : B R Ls →+* A :=
  e.comp (toS R S Ls : B R Ls →+* S)

/-- The marked evaluator extends exactly `e ∘ β`. -/
theorem markedEval_comp_algebraMap {A : Type*} [CommRing A] (e : S →+* A) :
    (markedEval R S Ls e).comp (algebraMap R (B R Ls)) = e.comp (algebraMap R S) := by
  ext r
  simp [markedEval]

/-- If the separately checked local equality `e ∘ β = s` holds, the marked evaluator
restricts to the original residue `s` on `R`. -/
theorem markedEval_restrict_eq_residue {A : Type*} [CommRing A] (e : S →+* A)
    (s : R →+* A) (hloc : e.comp (algebraMap R S) = s) :
    (markedEval R S Ls e).comp (algebraMap R (B R Ls)) = s := by
  rw [markedEval_comp_algebraMap, hloc]

end CanonicalMap

end GateAKernels.EllipticCoverBridge
