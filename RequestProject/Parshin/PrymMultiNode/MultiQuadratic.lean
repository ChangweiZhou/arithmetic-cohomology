module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.PrymMultiNode

/-!
An actual two-node quadratic chart, obtained by adjoining two square roots
successively. The commuting coefficient involutions are constructed on this
algebra, and the simultaneous signed fixed vectors are classified from their
four actual coefficients. No geometric cover, Hodge lattice, or character
multiplicity is supplied by this algebra calculation.
-/

variable {A : Type*} [CommRing A] (t₁ t₂ : A)

abbrev FirstNodeAlgebra := QuadraticAlgebra A t₁ 0
abbrev TwoNodeAlgebra :=
  QuadraticAlgebra (FirstNodeAlgebra t₁) (algebraMap A (FirstNodeAlgebra t₁) t₂) 0

abbrev TwoCharacter := Bool × Bool

def firstParameter : TwoNodeAlgebra t₁ t₂ :=
  algebraMap (FirstNodeAlgebra t₁) (TwoNodeAlgebra t₁ t₂) QuadraticAlgebra.omega

def secondParameter : TwoNodeAlgebra t₁ t₂ := QuadraticAlgebra.omega

def baseCoefficient (r : A) : TwoNodeAlgebra t₁ t₂ := ⟨⟨r,0⟩,0⟩

theorem baseCoefficient_eq_algebraMap (r : A) :
    baseCoefficient t₁ t₂ r = algebraMap A (TwoNodeAlgebra t₁ t₂) r := rfl

theorem baseCoefficient_one : baseCoefficient t₁ t₂ (1 : A) = 1 := rfl

theorem firstParameter_square : firstParameter t₁ t₂ ^ 2 = baseCoefficient t₁ t₂ t₁ := by
  ext <;> simp [firstParameter, baseCoefficient, pow_two]

theorem secondParameter_square : secondParameter t₁ t₂ ^ 2 = baseCoefficient t₁ t₂ t₂ := by
  ext <;> simp [secondParameter, baseCoefficient, pow_two]

def characterMonomial (χ : TwoCharacter) : TwoNodeAlgebra t₁ t₂ :=
  (if χ.1 then firstParameter t₁ t₂ else 1) *
    (if χ.2 then secondParameter t₁ t₂ else 1)

/-- Inner conjugation lifted coefficientwise to the second quadratic algebra.
It fixes the second square-root generator. -/
def firstGhost : TwoNodeAlgebra t₁ t₂ →ₗ[A] TwoNodeAlgebra t₁ t₂ where
  toFun x := ⟨star x.re, star x.im⟩
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp

/-- Conjugation in the second quadratic algebra, fixing the first algebra. -/
def secondGhost : TwoNodeAlgebra t₁ t₂ →ₗ[A] TwoNodeAlgebra t₁ t₂ where
  toFun x := star x
  map_add' x y := by simp
  map_smul' r x := by ext <;> simp

theorem firstGhost_involutive : Function.Involutive (firstGhost t₁ t₂) := by
  intro x
  ext <;> simp [firstGhost]

theorem secondGhost_involutive : Function.Involutive (secondGhost t₁ t₂) := by
  intro x
  exact star_star x

theorem ghosts_commute (x : TwoNodeAlgebra t₁ t₂) :
    firstGhost t₁ t₂ (secondGhost t₁ t₂ x) =
      secondGhost t₁ t₂ (firstGhost t₁ t₂ x) := by
  ext <;> simp [firstGhost, secondGhost]

theorem firstGhost_mul (x y : TwoNodeAlgebra t₁ t₂) :
    firstGhost t₁ t₂ (x*y) = firstGhost t₁ t₂ x * firstGhost t₁ t₂ y := by
  ext <;> simp [firstGhost, star_mul] <;> ring

theorem secondGhost_mul (x y : TwoNodeAlgebra t₁ t₂) :
    secondGhost t₁ t₂ (x*y) = secondGhost t₁ t₂ x * secondGhost t₁ t₂ y := by
  simp only [secondGhost, LinearMap.coe_mk, AddHom.coe_mk, star_mul, mul_comm]

theorem ghosts_on_parameters :
    firstGhost t₁ t₂ (firstParameter t₁ t₂) = -firstParameter t₁ t₂ ∧
    firstGhost t₁ t₂ (secondParameter t₁ t₂) = secondParameter t₁ t₂ ∧
    secondGhost t₁ t₂ (firstParameter t₁ t₂) = firstParameter t₁ t₂ ∧
    secondGhost t₁ t₂ (secondParameter t₁ t₂) = -secondParameter t₁ t₂ := by
  and_intros <;> ext <;> simp [firstGhost, secondGhost, firstParameter, secondParameter]

/-- The first generator is an actual A-algebra automorphism. -/
def firstGhostAlgHom : TwoNodeAlgebra t₁ t₂ →ₐ[A] TwoNodeAlgebra t₁ t₂ where
  toFun := firstGhost t₁ t₂
  map_zero' := map_zero _
  map_one' := by
    change firstGhost t₁ t₂ (baseCoefficient t₁ t₂ 1) = baseCoefficient t₁ t₂ 1
    ext <;> simp [firstGhost, baseCoefficient]
  map_add' := map_add _
  map_mul' := firstGhost_mul t₁ t₂
  commutes' r := by
    change firstGhost t₁ t₂ (baseCoefficient t₁ t₂ r) = baseCoefficient t₁ t₂ r
    ext <;> simp [firstGhost, baseCoefficient]

def firstGhostAlgEquiv : TwoNodeAlgebra t₁ t₂ ≃ₐ[A] TwoNodeAlgebra t₁ t₂ :=
  AlgEquiv.ofBijective (firstGhostAlgHom t₁ t₂) (firstGhost_involutive t₁ t₂).bijective

/-- The second generator is likewise an actual A-algebra automorphism. -/
def secondGhostAlgHom : TwoNodeAlgebra t₁ t₂ →ₐ[A] TwoNodeAlgebra t₁ t₂ where
  toFun := secondGhost t₁ t₂
  map_zero' := map_zero _
  map_one' := by
    change secondGhost t₁ t₂ (baseCoefficient t₁ t₂ 1) = baseCoefficient t₁ t₂ 1
    ext <;> simp [secondGhost, baseCoefficient]
  map_add' := map_add _
  map_mul' := secondGhost_mul t₁ t₂
  commutes' r := by
    change secondGhost t₁ t₂ (baseCoefficient t₁ t₂ r) = baseCoefficient t₁ t₂ r
    ext <;> simp [secondGhost, baseCoefficient]

def secondGhostAlgEquiv : TwoNodeAlgebra t₁ t₂ ≃ₐ[A] TwoNodeAlgebra t₁ t₂ :=
  AlgEquiv.ofBijective (secondGhostAlgHom t₁ t₂) (secondGhost_involutive t₁ t₂).bijective

/-- The four actual coefficients, with first bit recording the first root. -/
def coefficient (x : TwoNodeAlgebra t₁ t₂) : TwoCharacter → A
  | (false,false) => x.re.re
  | (true,false) => x.re.im
  | (false,true) => x.im.re
  | (true,true) => x.im.im

def coefficientEquiv : TwoNodeAlgebra t₁ t₂ ≃ₗ[A] (TwoCharacter → A) where
  toFun := coefficient t₁ t₂
  invFun c := ⟨⟨c (false,false),c (true,false)⟩,
    ⟨c (false,true),c (true,true)⟩⟩
  left_inv x := rfl
  right_inv c := by
    funext χ
    rcases χ with ⟨b₁,b₂⟩
    cases b₁ <;> cases b₂ <;> rfl
  map_add' x y := by
    funext χ
    rcases χ with ⟨b₁,b₂⟩
    cases b₁ <;> cases b₂ <;> rfl
  map_smul' r x := by
    funext χ
    rcases χ with ⟨b₁,b₂⟩
    cases b₁ <;> cases b₂ <;> rfl

theorem coefficient_injective : Function.Injective (coefficient t₁ t₂) :=
  (coefficientEquiv t₁ t₂).injective

def signed {M : Type*} [Neg M] (b : Bool) (x : M) : M := if b then -x else x

theorem coefficient_signed (b : Bool) (x : TwoNodeAlgebra t₁ t₂) (ψ : TwoCharacter) :
    coefficient t₁ t₂ (signed b x) ψ = signed b (coefficient t₁ t₂ x ψ) := by
  cases b <;> rcases ψ with ⟨b₁,b₂⟩ <;> cases b₁ <;> cases b₂ <;>
    simp [signed, coefficient]

theorem coefficient_firstGhost (x : TwoNodeAlgebra t₁ t₂) (ψ : TwoCharacter) :
    coefficient t₁ t₂ (firstGhost t₁ t₂ x) ψ =
      signed ψ.1 (coefficient t₁ t₂ x ψ) := by
  rcases ψ with ⟨b₁,b₂⟩
  cases b₁ <;> cases b₂ <;> simp [firstGhost, coefficient, signed]

theorem coefficient_secondGhost (x : TwoNodeAlgebra t₁ t₂) (ψ : TwoCharacter) :
    coefficient t₁ t₂ (secondGhost t₁ t₂ x) ψ =
      signed ψ.2 (coefficient t₁ t₂ x ψ) := by
  rcases ψ with ⟨b₁,b₂⟩
  cases b₁ <;> cases b₂ <;> simp [secondGhost, coefficient, signed]

theorem coefficient_monomial (χ ψ : TwoCharacter) (r : A) :
    coefficient t₁ t₂ (characterMonomial t₁ t₂ χ * baseCoefficient t₁ t₂ r) ψ =
      if ψ = χ then r else 0 := by
  rcases χ with ⟨b₁,b₂⟩
  rcases ψ with ⟨c₁,c₂⟩
  cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
    simp [coefficient, characterMonomial, firstParameter, secondParameter, baseCoefficient]

theorem coefficient_characterMonomial (χ ψ : TwoCharacter) :
    coefficient t₁ t₂ (characterMonomial t₁ t₂ χ) ψ =
      if ψ = χ then 1 else 0 := by
  simpa only [baseCoefficient_one, mul_one] using coefficient_monomial t₁ t₂ χ ψ (1 : A)

/-- Restricting the two algebra generators to the diagonal subgroup fixes
the mixed root product. Such a restriction changes the invariant problem. -/
theorem diagonalGhost_fixes_mixed :
    firstGhost t₁ t₂ (secondGhost t₁ t₂ (characterMonomial t₁ t₂ (true,true))) =
      characterMonomial t₁ t₂ (true,true) := by
  ext <;> simp [firstGhost, secondGhost, characterMonomial, firstParameter, secondParameter]

def simultaneousFixed (χ : TwoCharacter) (x : TwoNodeAlgebra t₁ t₂) : Prop :=
  signed χ.1 (firstGhost t₁ t₂ x) = x ∧
    signed χ.2 (secondGhost t₁ t₂ x) = x

variable [Invertible (2 : A)]

theorem two_regular (x : A) (h : x = -x) : x = 0 := by
  apply (isUnit_of_invertible (2 : A)).mul_left_injective
  have h₂ : (2 : A)*x = 0 := by linear_combination h
  simpa only [mul_comm, mul_zero, zero_mul] using h₂

theorem signed_double_fixed_iff (b c : Bool) (x : A) :
    signed b (signed c x) = x ↔ b = c ∨ x = 0 := by
  have hNeg : -x = x ↔ x = 0 := by
    constructor
    · intro h; exact two_regular x h.symm
    · intro h; simp [h]
  cases b <;> cases c <;> simp [signed, hNeg]

/-- Simultaneous fixedness forces every coefficient outside the character
monomial to vanish. This is the actual two-generator invariant calculation. -/
theorem simultaneousFixed_iff_support (χ : TwoCharacter) (x : TwoNodeAlgebra t₁ t₂) :
    simultaneousFixed t₁ t₂ χ x ↔
      ∀ ψ : TwoCharacter, ψ ≠ χ → coefficient t₁ t₂ x ψ = 0 := by
  constructor
  · rintro ⟨h₁,h₂⟩ ψ hψ
    have hFirst := congrArg (fun y => coefficient t₁ t₂ y ψ) h₁
    have hSecond := congrArg (fun y => coefficient t₁ t₂ y ψ) h₂
    dsimp only at hFirst hSecond
    rw [coefficient_signed, coefficient_firstGhost] at hFirst
    rw [coefficient_signed, coefficient_secondGhost] at hSecond
    rcases (signed_double_fixed_iff χ.1 ψ.1 _).mp hFirst with hBit₁ | hZero
    · rcases (signed_double_fixed_iff χ.2 ψ.2 _).mp hSecond with hBit₂ | hZero
      · exact (hψ (Prod.ext hBit₁.symm hBit₂.symm)).elim
      · exact hZero
    · exact hZero
  · intro h
    constructor
    all_goals
      apply coefficient_injective t₁ t₂
      funext ψ
      rw [coefficient_signed]
    · rw [coefficient_firstGhost]
      by_cases hψ : ψ = χ
      · subst ψ; cases χ.1 <;> simp [signed]
      · simp [h ψ hψ, signed]
    · rw [coefficient_secondGhost]
      by_cases hψ : ψ = χ
      · subst ψ; cases χ.2 <;> simp [signed]
      · simp [h ψ hψ, signed]

/-- Every simultaneous invariant is uniquely an A-coefficient times its
actual square-root character monomial. -/
theorem simultaneousFixed_iff_monomial (χ : TwoCharacter) (x : TwoNodeAlgebra t₁ t₂) :
    simultaneousFixed t₁ t₂ χ x ↔
      x = characterMonomial t₁ t₂ χ *
        baseCoefficient t₁ t₂ (coefficient t₁ t₂ x χ) := by
  rw [simultaneousFixed_iff_support]
  constructor
  · intro h
    apply coefficient_injective t₁ t₂
    funext ψ
    rw [coefficient_monomial]
    by_cases hψ : ψ = χ
    · simp [hψ]
    · simp [hψ, h ψ hψ]
  · intro h ψ hψ
    rw [h, coefficient_monomial]
    simp [hψ]

/-- The extra diagonal invariant is not fixed by the full μ₂² action with
trivial source character. This rules out replacing the group by its diagonal
subgroup while retaining the same claimed invariant lattice. -/
theorem mixed_not_full_trivial_invariant [Nontrivial A] :
    ¬ simultaneousFixed t₁ t₂ (false,false)
      (characterMonomial t₁ t₂ (true,true)) := by
  intro h
  have hZero := (simultaneousFixed_iff_support t₁ t₂ (false,false) _).mp h
    (true,true) (by decide)
  rw [coefficient_characterMonomial] at hZero
  simp at hZero

/-- The character monomial inclusion is an actual A-linear map. -/
def monomialLinear (χ : TwoCharacter) : A →ₗ[A] TwoNodeAlgebra t₁ t₂ :=
  (coefficientEquiv t₁ t₂).symm.toLinearMap.comp
    (LinearMap.single A (fun _ : TwoCharacter => A) χ)

omit [Invertible (2 : A)] in
theorem monomialLinear_apply (χ : TwoCharacter) (r : A) :
    monomialLinear t₁ t₂ χ r =
      characterMonomial t₁ t₂ χ * baseCoefficient t₁ t₂ r := by
  apply coefficient_injective t₁ t₂
  funext ψ
  change ((coefficientEquiv t₁ t₂)
    ((coefficientEquiv t₁ t₂).symm (Pi.single χ r))) ψ = _
  rw [LinearEquiv.apply_symm_apply, coefficient_monomial]
  simp [Pi.single_apply, eq_comm]

theorem monomialLinear_fixed (χ : TwoCharacter) (r : A) :
    simultaneousFixed t₁ t₂ χ (monomialLinear t₁ t₂ χ r) := by
  apply (simultaneousFixed_iff_support t₁ t₂ χ _).mpr
  intro ψ hψ
  rw [monomialLinear_apply, coefficient_monomial]
  simp [hψ]

omit [Invertible (2 : A)] in
theorem monomialLinear_coefficient (χ : TwoCharacter) (r : A) :
    coefficient t₁ t₂ (monomialLinear t₁ t₂ χ r) χ = r := by
  rw [monomialLinear_apply, coefficient_monomial]
  simp

section FramedModule
variable {J : Type*}

/-- A signed coefficient involution on the actual free chart module. -/
def framedGhost (g : TwoNodeAlgebra t₁ t₂ →ₗ[A] TwoNodeAlgebra t₁ t₂)
    (bit : J → Bool) :
    (J → TwoNodeAlgebra t₁ t₂) →ₗ[A] (J → TwoNodeAlgebra t₁ t₂) where
  toFun x j := signed (bit j) (g (x j))
  map_add' x y := by
    funext j
    cases h : bit j <;> simp [signed, h, map_add, add_comm]
  map_smul' r x := by
    funext j
    cases h : bit j <;> simp [signed, h, map_smul]

/-- Full simultaneous μ₂² invariants, not a prescribed image submodule. -/
def framedInvariants (χ : J → TwoCharacter) : Submodule A (J → TwoNodeAlgebra t₁ t₂) :=
  LinearMap.ker (framedGhost t₁ t₂ (firstGhost t₁ t₂) (fun j => (χ j).1) -
    LinearMap.id) ⊓
  LinearMap.ker (framedGhost t₁ t₂ (secondGhost t₁ t₂) (fun j => (χ j).2) -
    LinearMap.id)

omit [Invertible (2 : A)] in
theorem framedInvariants_iff (χ : J → TwoCharacter) (x : J → TwoNodeAlgebra t₁ t₂) :
    x ∈ framedInvariants t₁ t₂ χ ↔ ∀ j, simultaneousFixed t₁ t₂ (χ j) (x j) := by
  change (_ - x = 0 ∧ _ - x = 0) ↔ _
  rw [sub_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨h₁,h₂⟩ j
    exact ⟨congrFun h₁ j, congrFun h₂ j⟩
  · intro h
    constructor
    · funext j; exact (h j).1
    · funext j; exact (h j).2

/-- All simultaneous invariants have this A-coordinate basis. In particular
there is no additional saturation or omitted mixed-coefficient invariant. -/
def framedInvariantCoordinates (χ : J → TwoCharacter) :
    (J → A) ≃ₗ[A] framedInvariants t₁ t₂ χ where
  toFun x := ⟨fun j => monomialLinear t₁ t₂ (χ j) (x j), by
    apply (framedInvariants_iff t₁ t₂ χ _).mpr
    intro j
    exact monomialLinear_fixed t₁ t₂ (χ j) (x j)⟩
  invFun x j := coefficient t₁ t₂ (x.val j) (χ j)
  left_inv x := by
    funext j
    exact monomialLinear_coefficient t₁ t₂ (χ j) (x j)
  right_inv x := by
    apply Subtype.ext
    funext j
    change monomialLinear t₁ t₂ (χ j) (coefficient t₁ t₂ (x.val j) (χ j)) = x.val j
    rw [monomialLinear_apply]
    exact ((simultaneousFixed_iff_monomial t₁ t₂ (χ j) (x.val j)).mp
      ((framedInvariants_iff t₁ t₂ χ x.val).mp x.property j)).symm
  map_add' x y := by
    apply Subtype.ext
    funext j
    exact map_add (monomialLinear t₁ t₂ (χ j)) (x j) (y j)
  map_smul' r x := by
    apply Subtype.ext
    funext j
    exact map_smul (monomialLinear t₁ t₂ (χ j)) r (x j)

theorem framedInvariantCoordinates_inclusion (χ : J → TwoCharacter)
    (x : J → A) (j : J) :
    (framedInvariantCoordinates t₁ t₂ χ x).val j =
      characterMonomial t₁ t₂ (χ j) * baseCoefficient t₁ t₂ (x j) :=
  monomialLinear_apply t₁ t₂ (χ j) (x j)

end FramedModule

end ArithCoh.Parshin.PrymMultiNode
