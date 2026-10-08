import RequestProject.Parshin.PrymCommonCover.PacketClass
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-!
# Actual deck characters, eigenspace multiplication, and the Walsh matrix

The group and integer-valued characters are constructed. Eigenspaces use
actual algebra or linear actions; products use actual algebra or graded
bilinear multiplication. Fourier projectors construct the characteristic-zero
linear decomposition. No geometric multiplication matrix is supplied.

Geometric identification with the covering canonical ring, actual H⁰/H¹
character decomposition, integral lattices, and metric comparison must be
separate precise standard inputs. Integer Walsh index does not imply
integral character splitting at two or a Quillen isometry.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCommonCover

/-- The nontrivial integer character of the two-element additive group. -/
def binarySign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

@[simp] theorem binarySign_zero : binarySign 0 = 1 := by decide

theorem binarySign_add : ∀ x y : ZMod 2,
    binarySign (x + y) = binarySign x * binarySign y := by decide

theorem binarySign_injective : Function.Injective binarySign := by decide

def binaryCharacter : AddChar (ZMod 2) ℤ where
  toFun := binarySign
  map_zero_eq_one' := binarySign_zero
  map_add_eq_mul' := binarySign_add

/-- The actual mod-two bilinear pairing on the deck label vector space. -/
def deckPairing (g : ℕ) (a x : DeckGroup g) : ZMod 2 := ∑ i, a i * x i

def deckPairingHom (g : ℕ) (a : DeckGroup g) : DeckGroup g →+ ZMod 2 where
  toFun := deckPairing g a
  map_zero' := by simp [deckPairing]
  map_add' x y := by simp [deckPairing, mul_add, Finset.sum_add_distrib]

/-- The rows of the Walsh matrix, as actual additive characters. -/
def deckCharacter (g : ℕ) (a : DeckGroup g) : AddChar (DeckGroup g) ℤ :=
  binaryCharacter.compAddMonoidHom (deckPairingHom g a)

@[simp] theorem deckCharacter_apply (g : ℕ) (a x : DeckGroup g) :
    deckCharacter g a x = binarySign (deckPairing g a x) := rfl

theorem deck_add_self (g : ℕ) (x : DeckGroup g) : x + x = 0 := by
  ext i
  change x i + x i = 0
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

@[simp] theorem deckPairing_single (g : ℕ) (a : DeckGroup g) (i : Fin (2 * g)) :
    deckPairing g a (Pi.single i 1) = a i := by
  classical
  simp [deckPairing, Pi.single_apply, mul_ite, eq_comm]

@[simp] theorem deckCharacter_zero (g : ℕ) : deckCharacter g 0 = 0 := by
  ext x
  simp [deckPairing]

theorem deckCharacter_injective (g : ℕ) : Function.Injective (deckCharacter g) := by
  intro a b hab
  ext i
  apply binarySign_injective
  have he := congrArg (fun χ : AddChar (DeckGroup g) ℤ => χ (Pi.single i 1)) hab
  simpa only [deckCharacter_apply, deckPairing_single] using he

theorem deckCharacter_add (g : ℕ) (a b : DeckGroup g) :
    deckCharacter g (a + b) = deckCharacter g a * deckCharacter g b := by
  ext x
  simp only [deckCharacter_apply, AddChar.mul_apply]
  have hd : deckPairing g (a + b) x = deckPairing g a x + deckPairing g b x := by
    simp [deckPairing, add_mul, Finset.sum_add_distrib]
  rw [hd, binarySign_add]

/-- Exact integer orthogonality of the actual sixty-four (or general
`4^g`) rows; no orthogonality identity is an input. -/
theorem deckCharacter_orthogonality (g : ℕ) (a b : DeckGroup g) :
    ∑ x : DeckGroup g, deckCharacter g a x * deckCharacter g b x =
      if a = b then (coverDegree g : ℤ) else 0 := by
  classical
  simp_rw [← AddChar.mul_apply, ← deckCharacter_add]
  by_cases hab : a = b
  · subst b
    rw [deck_add_self, deckCharacter_zero]
    simp [coverDegree, pow_mul]
  · have hn : a + b ≠ 0 := by
      intro hz
      apply hab
      have hh := congrArg (fun v : DeckGroup g => v + b) hz
      simpa only [add_assoc, deck_add_self, add_zero, zero_add] using hh
    have hc : deckCharacter g (a + b) ≠ 0 := by
      intro hc
      apply hn
      apply deckCharacter_injective g
      simpa only [deckCharacter_zero] using hc
    rw [if_neg hab]
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr hc

/-- The actual integer character matrix, with rows and columns both
indexed by the constructed deck group. -/
def walshMatrix (g : ℕ) : Matrix (DeckGroup g) (DeckGroup g) ℤ :=
  fun a x => deckCharacter g a x

theorem walshMatrix_mul_transpose (g : ℕ) :
    walshMatrix g * (walshMatrix g).transpose =
      (coverDegree g : ℤ) • (1 : Matrix (DeckGroup g) (DeckGroup g) ℤ) := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  simpa [walshMatrix, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul] using deckCharacter_orthogonality g a b

/-- Kernel-checked construction of the `64×64` orthogonality statement. -/
theorem walsh64_mul_transpose :
    walshMatrix 3 * (walshMatrix 3).transpose =
      (64 : ℤ) • (1 : Matrix (DeckGroup 3) (DeckGroup 3) ℤ) := by
  simpa only [coverDegree_genus_three] using walshMatrix_mul_transpose 3

/-- The determinant absolute value of the actual integer Walsh matrix.
Its interpretation as an index concerns the regular representation lattice,
not a cohomological integral splitting at dyadic places. -/
theorem walsh64_abs_det : |(walshMatrix 3).det| = (2 : ℤ) ^ 192 := by
  have hd := congrArg Matrix.det walsh64_mul_transpose
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one] at hd
  have hs : |(walshMatrix 3).det| ^ 2 = ((2 : ℤ) ^ 192) ^ 2 := by
    rw [sq_abs, pow_two]
    norm_num [deckGroup_card, coverDegree] at hd ⊢
    exact hd
  exact (sq_eq_sq₀ (abs_nonneg _) (pow_nonneg (by norm_num) _)).mp hs

theorem walsh64_determinant_index : (walshMatrix 3).det.natAbs = 2 ^ 192 := by
  have hd := walsh64_abs_det
  rw [← Int.natCast_natAbs] at hd
  exact_mod_cast hd

section ActualAlgebraAction
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (g : ℕ) (ρ : Multiplicative (DeckGroup g) →* (A ≃ₐ[R] A))

/-- The actual common eigenspace for an actual algebra-automorphism deck
action. No decomposition into eigenspaces is assumed in its definition. -/
def characterSector (χ : AddChar (DeckGroup g) R) : Submodule R A where
  carrier := {x | ∀ h : DeckGroup g, ρ (Multiplicative.ofAdd h) x = χ h • x}
  zero_mem' := by intro h; simp
  add_mem' := by
    intro x y hx hy h
    rw [map_add, hx h, hy h, smul_add]
  smul_mem' := by
    intro r x hx h
    rw [map_smul, hx h, smul_comm]

/-- Products belong to the product-character sector by actual algebra
multiplication and actual deck automorphisms. -/
theorem characterSector_mul {χ ψ : AddChar (DeckGroup g) R} {x y : A}
    (hx : x ∈ characterSector g ρ χ) (hy : y ∈ characterSector g ρ ψ) :
    x * y ∈ characterSector g ρ (χ * ψ) := by
  intro h
  rw [map_mul, hx h, hy h]
  simp only [AddChar.mul_apply, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]

/-- Every character of this actual exponent-two deck group has square
trivial. This does not require an integral character decomposition. -/
theorem deckCharacter_square (χ : AddChar (DeckGroup g) R) : χ * χ = 0 := by
  ext h
  simp only [AddChar.mul_apply, AddChar.zero_apply]
  rw [← χ.map_add_eq_mul, deck_add_self, χ.map_zero_eq_one]

/-- Thus the actual square of a nontrivial character sector is invariant,
which is the algebraic source of each individual Prym multiplication. -/
theorem characterSector_square_invariant {χ : AddChar (DeckGroup g) R} {x y : A}
    (hx : x ∈ characterSector g ρ χ) (hy : y ∈ characterSector g ρ χ) :
    x * y ∈ characterSector g ρ 0 := by
  simpa only [deckCharacter_square] using characterSector_mul g ρ hx hy

/-- Explicit invariant membership of the resulting product. -/
theorem square_sector_product_fixed {χ : AddChar (DeckGroup g) R} {x y : A}
    (hx : x ∈ characterSector g ρ χ) (hy : y ∈ characterSector g ρ χ)
    (h : DeckGroup g) : ρ (Multiplicative.ofAdd h) (x * y) = x * y := by
  have hh := characterSector_square_invariant g ρ hx hy h
  simpa using hh

end ActualAlgebraAction

theorem deckPairing_symm (g : ℕ) (a x : DeckGroup g) :
    deckPairing g a x = deckPairing g x a := by
  simp only [deckPairing, mul_comm]

theorem deckCharacter_symm (g : ℕ) (a x : DeckGroup g) :
    deckCharacter g a x = deckCharacter g x a := by
  simp only [deckCharacter_apply, deckPairing_symm]

section ScalarCharacters
variable (K : Type*) [CommRing K]

/-- Actual scalar extension of the integral deck character. -/
def scalarDeckCharacter (g : ℕ) (a : DeckGroup g) : AddChar (DeckGroup g) K :=
  (Int.castRingHom K).toMonoidHom.compAddChar (deckCharacter g a)

@[simp] theorem scalarDeckCharacter_apply (g : ℕ) (a h : DeckGroup g) :
    scalarDeckCharacter K g a h = (deckCharacter g a h : K) := rfl

@[simp] theorem scalarDeckCharacter_zero (g : ℕ) :
    scalarDeckCharacter K g 0 = 0 := by
  ext h
  simp

theorem scalarDeckCharacter_symm (g : ℕ) (a h : DeckGroup g) :
    scalarDeckCharacter K g a h = scalarDeckCharacter K g h a := by
  simp only [scalarDeckCharacter_apply, deckCharacter_symm]

theorem scalarDeckCharacter_square (g : ℕ) (a h : DeckGroup g) :
    scalarDeckCharacter K g a h * scalarDeckCharacter K g a h = 1 := by
  rw [← AddChar.map_add_eq_mul, deck_add_self, AddChar.map_zero_eq_one]

theorem scalarDeckCharacter_orthogonality (g : ℕ) (a b : DeckGroup g) :
    ∑ h : DeckGroup g, scalarDeckCharacter K g a h * scalarDeckCharacter K g b h =
      if a = b then (coverDegree g : K) else 0 := by
  classical
  have hc := congrArg (Int.castRingHom K) (deckCharacter_orthogonality g a b)
  simpa only [map_sum, map_mul, apply_ite, Int.coe_castRingHom, Int.cast_natCast, map_zero,
    scalarDeckCharacter_apply] using hc

theorem scalarDeckCharacter_sum (g : ℕ) (h : DeckGroup g) :
    ∑ a : DeckGroup g, scalarDeckCharacter K g a h =
      if h = 0 then (coverDegree g : K) else 0 := by
  classical
  calc
    _ = ∑ a : DeckGroup g,
        scalarDeckCharacter K g h a * scalarDeckCharacter K g 0 a := by
      apply Finset.sum_congr rfl
      intro a _
      rw [scalarDeckCharacter_symm K g a h, scalarDeckCharacter_zero,
        AddChar.zero_apply, mul_one]
    _ = _ := scalarDeckCharacter_orthogonality K g h 0

end ScalarCharacters

section LinearDeckSectors
variable {K V W U : Type*} [CommRing K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]
  (g : ℕ) (ρ : Representation K (Multiplicative (DeckGroup g)) V)

/-- Simultaneous eigenspace of an actual linear action. This applies to
individual cohomology groups without incorrectly giving them a ring. -/
def linearCharacterSector (χ : AddChar (DeckGroup g) K) : Submodule K V where
  carrier := {v | ∀ h : DeckGroup g, ρ (Multiplicative.ofAdd h) v = χ h • v}
  zero_mem' := by intro h; simp
  add_mem' := by intro x y hx hy h; rw [map_add, hx h, hy h, smul_add]
  smul_mem' := by intro r x hx h; rw [map_smul, hx h, smul_comm]

/-- Deck equivariance of the actual bilinear multiplication produces the
product-character sector. Neither a final Prym matrix nor a decomposition
of the source is an input. -/
theorem linearCharacterSector_product
    (σ : Representation K (Multiplicative (DeckGroup g)) W)
    (τ : Representation K (Multiplicative (DeckGroup g)) U)
    (m : V →ₗ[K] W →ₗ[K] U)
    (hDeck : ∀ h x y, τ (Multiplicative.ofAdd h) (m x y) =
      m (ρ (Multiplicative.ofAdd h) x) (σ (Multiplicative.ofAdd h) y))
    {χ ψ : AddChar (DeckGroup g) K} {x : V} {y : W}
    (hx : x ∈ linearCharacterSector g ρ χ)
    (hy : y ∈ linearCharacterSector g σ ψ) :
    m x y ∈ linearCharacterSector g τ (χ * ψ) := by
  intro h
  rw [hDeck, hx h, hy h]
  simp only [AddChar.mul_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_smul]

/-- The multiplication from the actual degree-one sector to the actual
invariant degree-two target is a consequence of exponent two. -/
theorem linearCharacterSector_square_invariant
    (τ : Representation K (Multiplicative (DeckGroup g)) W)
    (m : V →ₗ[K] V →ₗ[K] W)
    (hDeck : ∀ h x y, τ (Multiplicative.ofAdd h) (m x y) =
      m (ρ (Multiplicative.ofAdd h) x) (ρ (Multiplicative.ofAdd h) y))
    {χ : AddChar (DeckGroup g) K} {x y : V}
    (hx : x ∈ linearCharacterSector g ρ χ)
    (hy : y ∈ linearCharacterSector g ρ χ) :
    m x y ∈ linearCharacterSector g τ 0 := by
  have hs : χ * χ = 0 := by
    ext h
    simp only [AddChar.mul_apply, AddChar.zero_apply]
    rw [← χ.map_add_eq_mul, deck_add_self, χ.map_zero_eq_one]
  simpa only [hs] using linearCharacterSector_product g ρ ρ τ m hDeck hx hy

end LinearDeckSectors

section GradedDeckMultiplication
variable {K : Type*} [CommRing K] (g : ℕ) (V : ℕ → Type*)
  [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  (ρ : ∀ n, Representation K (Multiplicative (DeckGroup g)) (V n))
  (m : ∀ n k, V n →ₗ[K] V k →ₗ[K] V (n + k))
  (hDeck : ∀ n k h x y, ρ (n + k) (Multiplicative.ofAdd h) (m n k x y) =
    m n k (ρ n (Multiplicative.ofAdd h) x) (ρ k (Multiplicative.ofAdd h) y))

include hDeck

/-- Actual graded multiplication respects character labels and grades.
For a covering canonical ring, the standard deck action and ordinary
section multiplication instantiate `ρ`, `m` and `hDeck`. -/
theorem graded_character_product (n k : ℕ) {χ ψ : AddChar (DeckGroup g) K}
    {x : V n} {y : V k}
    (hx : x ∈ linearCharacterSector g (ρ n) χ)
    (hy : y ∈ linearCharacterSector g (ρ k) ψ) :
    m n k x y ∈ linearCharacterSector g (ρ (n + k)) (χ * ψ) :=
  linearCharacterSector_product g (ρ n) (ρ k) (ρ (n + k)) (m n k) (hDeck n k) hx hy

theorem graded_degree_one_square_invariant {χ : AddChar (DeckGroup g) K}
    {x y : V 1}
    (hx : x ∈ linearCharacterSector g (ρ 1) χ)
    (hy : y ∈ linearCharacterSector g (ρ 1) χ) :
    m 1 1 x y ∈ linearCharacterSector g (ρ 2) 0 :=
  linearCharacterSector_square_invariant g (ρ 1) (ρ 2) (m 1 1) (hDeck 1 1) hx hy

end GradedDeckMultiplication

section CharacterProjectors
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (g : ℕ) (ρ : Representation K (Multiplicative (DeckGroup g)) V)

theorem coverDegree_cast_ne_zero : (coverDegree g : K) ≠ 0 := by
  apply Nat.cast_ne_zero.mpr
  unfold coverDegree
  positivity

/-- The actual Fourier projector; its target eigenspace and splitting
properties are proved below. It is only a characteristic-zero map and
does not construct a lattice splitting at dyadic places. -/
def characterProjector (a : DeckGroup g) : V →ₗ[K] V :=
  (coverDegree g : K)⁻¹ • ∑ h : DeckGroup g,
    scalarDeckCharacter K g a h • ρ (Multiplicative.ofAdd h)

@[simp] theorem characterProjector_apply (a : DeckGroup g) (v : V) :
    characterProjector g ρ a v = (coverDegree g : K)⁻¹ •
      ∑ h : DeckGroup g, scalarDeckCharacter K g a h • ρ (Multiplicative.ofAdd h) v := by
  simp only [characterProjector, LinearMap.smul_apply, LinearMap.sum_apply]

theorem characterProjector_on_sector (a b : DeckGroup g) {v : V}
    (hv : v ∈ linearCharacterSector g ρ (scalarDeckCharacter K g b)) :
    characterProjector g ρ a v = if a = b then v else 0 := by
  classical
  change ∀ h : DeckGroup g, ρ (Multiplicative.ofAdd h) v =
    scalarDeckCharacter K g b h • v at hv
  rw [characterProjector_apply]
  simp_rw [hv, smul_smul]
  rw [← Finset.sum_smul, scalarDeckCharacter_orthogonality]
  by_cases hab : a = b <;> simp [hab, smul_smul, coverDegree_cast_ne_zero (K := K) g]

/-- The projector image satisfies the actual deck eigenvector equations.
The proof changes variables by addition of the actual deck element. -/
theorem characterProjector_mem_sector (a : DeckGroup g) (v : V) :
    characterProjector g ρ a v ∈ linearCharacterSector g ρ (scalarDeckCharacter K g a) := by
  classical
  intro t
  simp only [characterProjector_apply]
  simp only [map_smul, map_sum]
  rw [smul_comm (scalarDeckCharacter K g a t)]
  congr 1
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft t) _ _ ?_
  intro h
  rw [smul_smul]
  change scalarDeckCharacter K g a h • ρ (Multiplicative.ofAdd t)
      (ρ (Multiplicative.ofAdd h) v) =
    (scalarDeckCharacter K g a t * scalarDeckCharacter K g a (t + h)) •
      ρ (Multiplicative.ofAdd (t + h)) v
  rw [AddChar.map_add_eq_mul]
  have hc : scalarDeckCharacter K g a t *
      (scalarDeckCharacter K g a t * scalarDeckCharacter K g a h) =
      scalarDeckCharacter K g a h := by
    rw [← mul_assoc, scalarDeckCharacter_square, one_mul]
  rw [hc]
  congr 1
  exact (congrArg (fun e : V →ₗ[K] V => e v)
    (ρ.map_mul (Multiplicative.ofAdd t) (Multiplicative.ofAdd h))).symm

theorem characterProjector_idempotent (a : DeckGroup g) (v : V) :
    characterProjector g ρ a (characterProjector g ρ a v) = characterProjector g ρ a v := by
  simpa using characterProjector_on_sector g ρ a a (characterProjector_mem_sector g ρ a v)

theorem characterProjector_range (a : DeckGroup g) :
    LinearMap.range (characterProjector g ρ a) =
      linearCharacterSector g ρ (scalarDeckCharacter K g a) := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    exact characterProjector_mem_sector g ρ a x
  · intro v hv
    exact ⟨v, by simpa using characterProjector_on_sector g ρ a a hv⟩

/-- The full redundant projector family reconstructs every vector. -/
theorem characterProjector_sum (v : V) :
    ∑ a : DeckGroup g, characterProjector g ρ a v = v := by
  classical
  simp only [characterProjector_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_smul, scalarDeckCharacter_sum]
  simp [coverDegree_cast_ne_zero (K := K) g, smul_smul]

/-- Explicit characteristic-zero character decomposition of the actual
representation. The maps are projectors and summation, not decomposition
data supplied by the geometric producer. -/
def characterDecomposition : V ≃ₗ[K]
    ((a : DeckGroup g) → linearCharacterSector g ρ (scalarDeckCharacter K g a)) where
  toFun v a := ⟨characterProjector g ρ a v, characterProjector_mem_sector g ρ a v⟩
  invFun w := ∑ a : DeckGroup g, (w a : V)
  map_add' x y := by
    ext a
    exact (characterProjector g ρ a).map_add x y
  map_smul' r v := by
    ext a
    exact (characterProjector g ρ a).map_smul r v
  left_inv v := characterProjector_sum g ρ v
  right_inv w := by
    ext a
    change characterProjector g ρ a (∑ b : DeckGroup g, (w b : V)) = (w a : V)
    simp only [map_sum]
    simp_rw [characterProjector_on_sector g ρ a _ (w _).property]
    simp

end CharacterProjectors

section PullbackNormalization
variable {V W Vt Wt : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Vt] [Module ℂ Vt] [AddCommGroup Wt] [Module ℂ Wt]

/-- Transport of actual bilinear multiplication under a compatible
pullback. Both normalized maps have the same scalar; the residual scalar
is derived from bilinearity rather than supplied as the final result. -/
theorem normalized_pullback_product
    (m : V →ₗ[ℂ] V →ₗ[ℂ] W) (mt : Vt →ₗ[ℂ] Vt →ₗ[ℂ] Wt)
    (p : V →ₗ[ℂ] Vt) (q : W →ₗ[ℂ] Wt)
    (hproduct : ∀ x y, mt (p x) (p y) = q (m x y)) (a : ℂ) (x y : V) :
    mt ((a • p) x) ((a • p) y) = a • ((a • q) (m x y)) := by
  simp [LinearMap.smul_apply, hproduct, smul_smul]

/-- The genus-three cover's normalized multiplication scalar is `1/8`,
conditional on the standard geometric pullback multiplication comparison. -/
theorem normalized_degree64_product
    (m : V →ₗ[ℂ] V →ₗ[ℂ] W) (mt : Vt →ₗ[ℂ] Vt →ₗ[ℂ] Wt)
    (p : V →ₗ[ℂ] Vt) (q : W →ₗ[ℂ] Wt)
    (hproduct : ∀ x y, mt (p x) (p y) = q (m x y)) (x y : V) :
    mt (((1 / 8 : ℂ) • p) x) (((1 / 8 : ℂ) • p) y) =
      (1 / 8 : ℂ) • (((1 / 8 : ℂ) • q) (m x y)) :=
  normalized_pullback_product m mt p q hproduct _ x y

end PullbackNormalization

section L2Normalization
variable {V Vt : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt]

/-- Standard covering integration is retained as the exact raw pullback
Gram identity. Normalization proves this actual inner-product equality;
it does not supply a Quillen or intrinsic-cover Arakelov metric isometry. -/
theorem normalized_degree64_inner (p : V →ₗ[ℂ] Vt)
    (hL2 : ∀ x y, inner ℂ (p x) (p y) = (64 : ℂ) * inner ℂ x y) (x y : V) :
    inner ℂ (((1 / 8 : ℂ) • p) x) (((1 / 8 : ℂ) • p) y) = inner ℂ x y := by
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, hL2,
    map_div₀, map_one, map_ofNat]
  norm_num <;> ring

/-- An actual isometric pullback map for the pulled-back L² metrics. -/
def normalized_degree64_isometry (p : V →ₗ[ℂ] Vt)
    (hL2 : ∀ x y, inner ℂ (p x) (p y) = (64 : ℂ) * inner ℂ x y) : V →ₗᵢ[ℂ] Vt :=
  ((1 / 8 : ℂ) • p).isometryOfInner (normalized_degree64_inner p hL2)

/-- If the standard geometric pullback comparison is onto the actual
character sector, its normalized map is a genuine L² isometric
equivalence. This still concerns pulled-back metrics only. -/
def normalized_degree64_unitary (p : V →ₗ[ℂ] Vt)
    (hL2 : ∀ x y, inner ℂ (p x) (p y) = (64 : ℂ) * inner ℂ x y)
    (hp : Function.Surjective p) : V ≃ₗᵢ[ℂ] Vt :=
  LinearIsometryEquiv.ofSurjective (normalized_degree64_isometry p hL2) (by
    intro y
    obtain ⟨x, hx⟩ := hp ((8 : ℂ) • y)
    refine ⟨x, ?_⟩
    change (1 / 8 : ℂ) • p x = y
    rw [hx, smul_smul]
    norm_num)

end L2Normalization

section CharacterSectorOrthogonality
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Orthogonality is derived from the raw deck invariance of the actual
L² inner product and the constructed, distinct characters. It is not a
metric decomposition assumed in the geometric input. -/
theorem distinct_character_sectors_orthogonal (g : ℕ)
    (ρ : Representation ℂ (Multiplicative (DeckGroup g)) V)
    (hDeckInner : ∀ h x y, inner ℂ (ρ (Multiplicative.ofAdd h) x)
      (ρ (Multiplicative.ofAdd h) y) = inner ℂ x y)
    {a b : DeckGroup g} (hab : a ≠ b) {x y : V}
    (hx : x ∈ linearCharacterSector g ρ (scalarDeckCharacter ℂ g a))
    (hy : y ∈ linearCharacterSector g ρ (scalarDeckCharacter ℂ g b)) :
    inner ℂ x y = 0 := by
  classical
  have hχ : deckCharacter g a ≠ deckCharacter g b :=
    fun h => hab (deckCharacter_injective g h)
  obtain ⟨h, hh⟩ := DFunLike.ne_iff.mp hχ
  have hi := hDeckInner h x y
  rw [hx h, hy h, inner_smul_left, inner_smul_right] at hi
  by_cases ha : deckPairing g a h = 0 <;> by_cases hb : deckPairing g b h = 0 <;>
    simp [scalarDeckCharacter_apply, deckCharacter_apply, binarySign, ha, hb] at hh hi
  all_goals
    have ht : (2 : ℂ) * inner ℂ x y = 0 := by linear_combination -hi
    exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

end CharacterSectorOrthogonality

end ArithCoh.Parshin.PrymCommonCover
