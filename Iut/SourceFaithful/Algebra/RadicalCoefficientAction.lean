import Mathlib

/-!
# Generic finite radical coefficient action

Setting: `A` a commutative domain with fraction field `K`, `Ω` a field extension of `K`, with the
scalar tower `A → K → Ω`.  A `RadicalSystem A Ω q0` is a prescribed family `r N ∈ Ω` with
`r N ^ N = q0` (for `0 < N`) and `r M ^ (M / N) = r N` whenever `N ∣ M`, `0 < M`; `q0 ≠ 0`.

* `F K R N = K(r_N, {z | z^N = 1}) ⊆ Ω`, `O K R N = integralClosure A (F K R N)`,
  `J K R I N = radical (I · O_N)`.
* `G = Ω ≃ₐ[K] Ω` acts: `restrictF`, `restrictO` (with explicit inverse `σ⁻¹`, unit and
  multiplication laws), `J` is invariant (`J_map_restrictO`).
* Forced phase `zeta R N σ = σ(r_N)/r_N ∈ F_N`, `zeta_pow`, unit `zetaUnit` in `O_N`,
  `aut_r_eq`, cocycle law `zeta_mul`, `zetaUnit_mul`.
* For `N ∣ M`: inclusions `incF`, `incO`, equivariance, and `incF_zeta`, `incO_zetaUnit`:
  `ζ_N(σ) ↦ ζ_M(σ)^(M/N)`.
-/

noncomputable section

namespace GateAKernels.RadicalAction

variable {A K Ω : Type*} [CommRing A] [Field K] [Algebra A K] [Field Ω] [Algebra K Ω]
  [Algebra A Ω] [IsScalarTower A K Ω]

/-- A prescribed compatible system of radicals `r N` of `q0` (for positive `N`). -/
structure RadicalSystem (A Ω : Type*) [CommRing A] [Field Ω] [Algebra A Ω] (q0 : A) where
  q0_ne_zero : q0 ≠ 0
  r : ℕ → Ω
  pow_eq : ∀ N, 0 < N → r N ^ N = algebraMap A Ω q0
  compat : ∀ N M, 0 < M → N ∣ M → r M ^ (M / N) = r N

variable (K) in
/-- `F_N = K(r_N, {z | z^N = 1})`. -/
def F {q0 : A} (R : RadicalSystem A Ω q0) (N : ℕ) : IntermediateField K Ω :=
  IntermediateField.adjoin K (insert (R.r N) {z : Ω | z ^ N = 1})

variable {q0 : A} (R : RadicalSystem A Ω q0)

/-- Elements of `A` (viewed in `Ω`) are fixed by every `K`-automorphism. -/
theorem aut_algebraMap (σ : Ω ≃ₐ[K] Ω) (a : A) :
    σ (algebraMap A Ω a) = algebraMap A Ω a := by
  rw [IsScalarTower.algebraMap_apply A K Ω, σ.commutes]

variable (K) in
theorem algebraMap_q0_ne_zero [IsDomain A] [IsFractionRing A K] (hq0 : q0 ≠ 0) :
    algebraMap A Ω q0 ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply A K Ω]
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hq0)

variable (K) in
theorem r_ne_zero [IsDomain A] [IsFractionRing A K] {N : ℕ} (hN : 0 < N) : R.r N ≠ 0 := by
  intro h
  have := R.pow_eq N hN
  rw [h, zero_pow hN.ne'] at this
  exact algebraMap_q0_ne_zero K R.q0_ne_zero this.symm

/-- `σ(r_N)/r_N` is an `N`-th root of unity. -/
theorem phase_pow_eq_one [IsDomain A] [IsFractionRing A K] (σ : Ω ≃ₐ[K] Ω) {N : ℕ}
    (hN : 0 < N) :
    (σ (R.r N) / R.r N) ^ N = 1 := by
  rw [div_pow, ← map_pow, R.pow_eq N hN, aut_algebraMap]
  exact div_self (algebraMap_q0_ne_zero K R.q0_ne_zero)

omit [Algebra A K] [IsScalarTower A K Ω] in
theorem r_mem_F (N : ℕ) : R.r N ∈ F K R N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)

omit [Algebra A K] [IsScalarTower A K Ω] in
theorem rootOfUnity_mem_F {N : ℕ} {z : Ω} (hz : z ^ N = 1) : z ∈ F K R N :=
  IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ hz)

/-- Every `σ ∈ Aut_K(Ω)` sends `N`-th roots of unity to `N`-th roots of unity. -/
theorem aut_rootOfUnity (σ : Ω ≃ₐ[K] Ω) {N : ℕ} {z : Ω} (hz : z ^ N = 1) : σ z ^ N = 1 := by
  rw [← map_pow, hz, map_one]

/-- **(1)** Every `σ ∈ Aut_K(Ω)` preserves `F_N`. -/
theorem aut_mem_F [IsDomain A] [IsFractionRing A K] (σ : Ω ≃ₐ[K] Ω) {N : ℕ} {x : Ω}
    (hx : x ∈ F K R N) :
    σ x ∈ F K R N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact rootOfUnity_mem_F R (pow_zero _)
  have hle : (F K R N).map (σ : Ω →ₐ[K] Ω) ≤ F K R N := by
    rw [F, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | hy
    · have h1 : σ (R.r N) = (σ (R.r N) / R.r N) * R.r N := by
        rw [div_mul_cancel₀ _ (r_ne_zero K R hN)]
      change σ (R.r N) ∈ F K R N
      rw [h1]
      exact mul_mem (rootOfUnity_mem_F R (phase_pow_eq_one R σ hN)) (r_mem_F R N)
    · change σ y ∈ F K R N
      apply rootOfUnity_mem_F R
      rw [← map_pow, show y ^ N = 1 from hy, map_one]
  exact hle ⟨x, hx, rfl⟩


section Action

variable [IsDomain A] [IsFractionRing A K]

/-- **(1)** The restriction of `σ ∈ Aut_K(Ω)` to `F_N`, with inverse given by `σ⁻¹`. -/
def restrictF (σ : Ω ≃ₐ[K] Ω) (N : ℕ) : F K R N ≃ₐ[K] F K R N where
  toFun x := ⟨σ x, aut_mem_F R σ x.2⟩
  invFun x := ⟨σ⁻¹ x, aut_mem_F R σ⁻¹ x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply (x : Ω))
  right_inv x := Subtype.ext (σ.apply_symm_apply (x : Ω))
  map_mul' x y := Subtype.ext (map_mul σ (x : Ω) y)
  map_add' x y := Subtype.ext (map_add σ (x : Ω) y)
  commutes' c := Subtype.ext (σ.commutes c)

@[simp] theorem restrictF_apply_coe (σ : Ω ≃ₐ[K] Ω) (N : ℕ) (x : F K R N) :
    ((restrictF R σ N x : F K R N) : Ω) = σ x := rfl

theorem restrictF_symm (σ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    (restrictF R σ N).symm = restrictF R σ⁻¹ N := rfl

theorem restrictF_one (N : ℕ) : restrictF R (1 : Ω ≃ₐ[K] Ω) N = 1 := by
  ext x; rfl

theorem restrictF_mul (σ τ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    restrictF R (σ * τ) N = restrictF R σ N * restrictF R τ N := by
  ext x; rfl

theorem restrictF_inv (σ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    restrictF R σ⁻¹ N = (restrictF R σ N)⁻¹ := by
  ext x; rfl

/-- The restriction action as a group homomorphism `Aut_K(Ω) →* Aut_K(F_N)`. -/
def restrictHomF (N : ℕ) : (Ω ≃ₐ[K] Ω) →* (F K R N ≃ₐ[K] F K R N) where
  toFun σ := restrictF R σ N
  map_one' := restrictF_one R N
  map_mul' σ τ := restrictF_mul R σ τ N

variable (K) in
/-- `O_N = integralClosure A F_N`. -/
abbrev O (N : ℕ) : Subalgebra A (F K R N) := integralClosure A (F K R N)

omit [IsDomain A] [IsFractionRing A K] in
/-- Shortcut instance (avoids expensive typeclass search). -/
instance instCommRingO (N : ℕ) : CommRing (O K R N) := Subalgebra.toCommRing _

omit [IsDomain A] [IsFractionRing A K] in
instance instCommMonoidO (N : ℕ) : CommMonoid (O K R N) := (instCommRingO R N).toCommMonoid
omit [IsDomain A] [IsFractionRing A K] in
instance instMonoidO (N : ℕ) : Monoid (O K R N) := (instCommRingO R N).toMonoid
omit [IsDomain A] [IsFractionRing A K] in
instance instSemiringO (N : ℕ) : Semiring (O K R N) := (instCommRingO R N).toSemiring
omit [IsDomain A] [IsFractionRing A K] in
instance instCommSemiringO (N : ℕ) : CommSemiring (O K R N) := (instCommRingO R N).toCommSemiring

/-- **(2)** The restriction of `σ` to the integral closure `O_N`. -/
def restrictO (σ : Ω ≃ₐ[K] Ω) (N : ℕ) : O K R N ≃ₐ[A] O K R N where
  toFun x := ⟨restrictF R σ N x,
    x.2.map (((restrictF R σ N : F K R N ≃ₐ[K] F K R N) : F K R N →ₐ[K] F K R N).restrictScalars A)⟩
  invFun x := ⟨restrictF R σ⁻¹ N x,
    x.2.map (((restrictF R σ⁻¹ N : F K R N ≃ₐ[K] F K R N) :
      F K R N →ₐ[K] F K R N).restrictScalars A)⟩
  left_inv x := Subtype.ext ((restrictF R σ N).symm_apply_apply (x : F K R N))
  right_inv x := Subtype.ext ((restrictF R σ N).apply_symm_apply (x : F K R N))
  map_mul' x y := Subtype.ext (map_mul (restrictF R σ N) (x : F K R N) y)
  map_add' x y := Subtype.ext (map_add (restrictF R σ N) (x : F K R N) y)
  commutes' a := Subtype.ext (by
    change restrictF R σ N (algebraMap A (F K R N) a) = algebraMap A (F K R N) a
    rw [IsScalarTower.algebraMap_apply A K (F K R N), AlgEquiv.commutes])

/-- Inclusion / underlying-value formula for the restricted action on `O_N`. -/
@[simp] theorem restrictO_apply_coe (σ : Ω ≃ₐ[K] Ω) (N : ℕ) (x : O K R N) :
    (((restrictO R σ N x : O K R N) : F K R N) : Ω) = σ ((x : F K R N) : Ω) := rfl

theorem restrictO_apply_val (σ : Ω ≃ₐ[K] Ω) (N : ℕ) (x : O K R N) :
    ((restrictO R σ N x : O K R N) : F K R N) = restrictF R σ N x := rfl

/-- The original copy of `A` inside `O_N` is fixed. -/
theorem restrictO_algebraMap (σ : Ω ≃ₐ[K] Ω) (N : ℕ) (a : A) :
    restrictO R σ N (algebraMap A (O K R N) a) = algebraMap A (O K R N) a :=
  (restrictO R σ N).commutes a

omit [IsDomain A] [IsFractionRing A K] in
/-- The copy of `a ∈ A` in `O_N` has underlying value `a` in `Ω`. -/
theorem algebraMap_O_coe (N : ℕ) (a : A) :
    (((algebraMap A (O K R N) a : O K R N) : F K R N) : Ω) = algebraMap A Ω a := by
  change ((algebraMap A (F K R N) a : F K R N) : Ω) = algebraMap A Ω a
  rw [IsScalarTower.algebraMap_apply A K (F K R N), IsScalarTower.algebraMap_apply A K Ω]
  rfl

theorem restrictO_one (N : ℕ) : restrictO R (1 : Ω ≃ₐ[K] Ω) N = 1 := by
  ext x; rfl

theorem restrictO_mul (σ τ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    restrictO R (σ * τ) N = restrictO R σ N * restrictO R τ N := by
  ext x; rfl

theorem restrictO_inv (σ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    restrictO R σ⁻¹ N = (restrictO R σ N)⁻¹ := by
  ext x; rfl

theorem restrictO_symm (σ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    (restrictO R σ N).symm = restrictO R σ⁻¹ N := by
  ext x; rfl

/-- The restricted action on `O_N` as a group homomorphism. -/
def restrictHomO (N : ℕ) : (Ω ≃ₐ[K] Ω) →* (O K R N ≃ₐ[A] O K R N) where
  toFun σ := restrictO R σ N
  map_one' := restrictO_one R N
  map_mul' σ τ := restrictO_mul R σ τ N

variable (K) in
/-- `J_N = radical (I · O_N)` for an arbitrary ideal `I` of `A`. -/
def J (I : Ideal A) (N : ℕ) : Ideal (O K R N) :=
  (I.map (algebraMap A (O K R N))).radical

omit [IsDomain A] [IsFractionRing A K] in
/-- Any `A`-algebra endomorphism of `O_N` maps `J_N` into `J_N`. -/
theorem J_map_le_of_algHom (I : Ideal A) (N : ℕ) (e : O K R N →ₐ[A] O K R N) :
    (J K R I N).map e ≤ J K R I N := by
  rw [Ideal.map_le_iff_le_comap]
  rintro x ⟨n, hn⟩
  refine ⟨n, ?_⟩
  change e x ^ n ∈ I.map (algebraMap A (O K R N))
  rw [← map_pow]
  have hI : (I.map (algebraMap A (O K R N))).map (e : O K R N →+* O K R N) =
      I.map (algebraMap A (O K R N)) := by
    rw [Ideal.map_map, AlgHom.comp_algebraMap]
  rw [← hI]
  exact Ideal.mem_map_of_mem (e : O K R N →+* O K R N) hn

/-- **(3)** `J_N` is invariant under the integral-closure automorphism induced by `σ`. -/
theorem J_map_restrictO (I : Ideal A) (N : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    (J K R I N).map (restrictO R σ N) = J K R I N := by
  refine le_antisymm (J_map_le_of_algHom R I N (restrictO R σ N : O K R N →ₐ[A] O K R N)) ?_
  have h := J_map_le_of_algHom R I N (restrictO R σ⁻¹ N : O K R N →ₐ[A] O K R N)
  intro x hx
  have hx' : restrictO R σ⁻¹ N x ∈ J K R I N := h (Ideal.mem_map_of_mem _ hx)
  have : x = restrictO R σ N (restrictO R σ⁻¹ N x) := by
    rw [← restrictO_symm]; exact ((restrictO R σ N).apply_symm_apply x).symm
  rw [this]
  exact Ideal.mem_map_of_mem _ hx'

/-- `J_N` is invariant as a comap too (equivalent formulation). -/
theorem J_comap_restrictO (I : Ideal A) (N : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    (J K R I N).comap (restrictO R σ N) = J K R I N := by
  ext x
  constructor
  · intro hx
    have := Ideal.mem_map_of_mem (restrictO R σ⁻¹ N)
      (show restrictO R σ N x ∈ J K R I N from hx)
    rw [J_map_restrictO, ← restrictO_symm, AlgEquiv.symm_apply_apply] at this
    exact this
  · intro hx
    rw [Ideal.mem_comap, ← J_map_restrictO R I N σ]
    exact Ideal.mem_map_of_mem _ hx

/-! ### Forced phases -/

/-- `r_N` as an element of `F_N`. -/
def rF (N : ℕ) : F K R N := ⟨R.r N, r_mem_F R N⟩

omit [IsDomain A] [IsFractionRing A K] [Algebra A K] [IsScalarTower A K Ω] in
@[simp] theorem rF_coe (N : ℕ) : ((rF (K := K) R N : F K R N) : Ω) = R.r N := rfl

theorem rF_ne_zero {N : ℕ} (hN : 0 < N) : rF (K := K) R N ≠ 0 := by
  intro h
  exact r_ne_zero K R hN (congrArg Subtype.val h)

/-- **(4)** The forced phase `ζ_N(σ) = σ(r_N)/r_N ∈ F_N`. -/
def zeta (N : ℕ) (σ : Ω ≃ₐ[K] Ω) : F K R N := restrictF R σ N (rF R N) / rF R N

@[simp] theorem zeta_coe (N : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    ((zeta R N σ : F K R N) : Ω) = σ (R.r N) / R.r N := by
  rw [zeta, div_eq_mul_inv, div_eq_mul_inv, IntermediateField.coe_mul,
    IntermediateField.coe_inv]; rfl

theorem zeta_pow (σ : Ω ≃ₐ[K] Ω) {N : ℕ} (hN : 0 < N) : zeta R N σ ^ N = 1 := by
  apply Subtype.ext
  simp only [IntermediateField.coe_pow, zeta_coe, IntermediateField.coe_one]
  exact phase_pow_eq_one R σ hN

theorem zeta_ne_zero (σ : Ω ≃ₐ[K] Ω) {N : ℕ} (hN : 0 < N) : zeta R N σ ≠ 0 := by
  intro h
  have := zeta_pow R σ hN
  rw [h, zero_pow hN.ne'] at this
  exact zero_ne_one this

/-- `σ(r_N) = ζ_N(σ) · r_N` in `F_N`. -/
theorem restrictF_rF (σ : Ω ≃ₐ[K] Ω) {N : ℕ} (hN : 0 < N) :
    restrictF R σ N (rF R N) = zeta R N σ * rF R N := by
  rw [zeta, div_mul_cancel₀ _ (rF_ne_zero R hN)]

/-- `σ(r_N) = ζ_N(σ) · r_N` in `Ω`. -/
theorem aut_r_eq (σ : Ω ≃ₐ[K] Ω) {N : ℕ} (hN : 0 < N) :
    σ (R.r N) = (zeta R N σ : Ω) * R.r N := by
  have := congrArg Subtype.val (restrictF_rF R σ hN)
  simpa using this

/-- Semilinear cocycle law `ζ_N(στ) = σ(ζ_N(τ)) · ζ_N(σ)` (valid for every `N`). -/
theorem zeta_mul (σ τ : Ω ≃ₐ[K] Ω) (N : ℕ) :
    zeta R N (σ * τ) = restrictF R σ N (zeta R N τ) * zeta R N σ := by
  by_cases h : rF (K := K) R N = 0
  · simp [zeta, h]
  have h' : restrictF R σ N (rF R N) ≠ 0 := (map_ne_zero _).2 h
  simp only [zeta, map_div₀, restrictF_mul, AlgEquiv.mul_apply]
  field_simp

theorem zeta_one {N : ℕ} (hN : 0 < N) : zeta R N (1 : Ω ≃ₐ[K] Ω) = 1 := by
  rw [zeta, restrictF_one, AlgEquiv.one_apply, div_self (rF_ne_zero R hN)]

theorem zeta_isIntegral (σ : Ω ≃ₐ[K] Ω) {N : ℕ} (hN : 0 < N) :
    IsIntegral A (zeta R N σ) :=
  IsIntegral.of_pow hN (by rw [zeta_pow R σ hN]; exact isIntegral_one)

theorem zeta_inv_isIntegral (σ : Ω ≃ₐ[K] Ω) {N : ℕ} (hN : 0 < N) :
    IsIntegral A (zeta R N σ)⁻¹ :=
  IsIntegral.of_pow hN (by rw [inv_pow, zeta_pow R σ hN, inv_one]; exact isIntegral_one)

/-- **(4)** The literal unit of `O_N` given by `ζ_N(σ)`, built from integrality of `ζ_N(σ)`
and of its inverse. -/
def zetaUnit {N : ℕ} (hN : 0 < N) (σ : Ω ≃ₐ[K] Ω) : (O K R N)ˣ where
  val := ⟨zeta R N σ, zeta_isIntegral R σ hN⟩
  inv := ⟨(zeta R N σ)⁻¹, zeta_inv_isIntegral R σ hN⟩
  val_inv := Subtype.ext (mul_inv_cancel₀ (zeta_ne_zero R σ hN))
  inv_val := Subtype.ext (inv_mul_cancel₀ (zeta_ne_zero R σ hN))

@[simp] theorem zetaUnit_val {N : ℕ} (hN : 0 < N) (σ : Ω ≃ₐ[K] Ω) :
    (((zetaUnit R hN σ : O K R N) : F K R N)) = zeta R N σ := rfl

@[simp] theorem zetaUnit_inv_val {N : ℕ} (hN : 0 < N) (σ : Ω ≃ₐ[K] Ω) :
    ((((zetaUnit R hN σ)⁻¹ : (O K R N)ˣ) : O K R N) : F K R N) = (zeta R N σ)⁻¹ := rfl

theorem zetaUnit_pow {N : ℕ} (hN : 0 < N) (σ : Ω ≃ₐ[K] Ω) : zetaUnit R hN σ ^ N = 1 := by
  apply Units.ext; apply Subtype.ext
  simp [zeta_pow R σ hN]

/-- Semilinear multiplication formula for the unit-valued phase. -/
theorem zetaUnit_mul {N : ℕ} (hN : 0 < N) (σ τ : Ω ≃ₐ[K] Ω) :
    zetaUnit R hN (σ * τ) =
      Units.map (restrictO R σ N : O K R N →* O K R N) (zetaUnit R hN τ) * zetaUnit R hN σ := by
  apply Units.ext; apply Subtype.ext
  simp only [zetaUnit_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
    Subalgebra.coe_mul, restrictO_apply_val]
  exact zeta_mul R σ τ N

theorem zetaUnit_one {N : ℕ} (hN : 0 < N) : zetaUnit R hN (1 : Ω ≃ₐ[K] Ω) = 1 := by
  apply Units.ext; apply Subtype.ext
  exact zeta_one R hN

/-! ### Change of level `N ∣ M` -/

omit [IsDomain A] [IsFractionRing A K] [Algebra A K] [IsScalarTower A K Ω] in
theorem F_le {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) : F K R N ≤ F K R M := by
  rw [F, IntermediateField.adjoin_le_iff]
  rintro y (rfl | hy)
  · rw [← R.compat N M hM hNM]
    exact pow_mem (r_mem_F R M) _
  · obtain ⟨k, rfl⟩ := hNM
    apply rootOfUnity_mem_F R
    rw [pow_mul, show y ^ N = 1 from hy, one_pow]

/-- **(5)** The natural inclusion `F_N → F_M`. -/
def incF {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) : F K R N →ₐ[K] F K R M :=
  IntermediateField.inclusion (F_le R hM hNM)

omit [IsDomain A] [IsFractionRing A K] [Algebra A K] [IsScalarTower A K Ω] in
@[simp] theorem incF_coe {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (x : F K R N) :
    ((incF (K := K) R hM hNM x : F K R M) : Ω) = x :=
  IntermediateField.coe_inclusion _ x

/-- **(5)** The natural inclusion `O_N → O_M`. -/
def incO {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) : O K R N →ₐ[A] O K R M :=
  AlgHom.codRestrict (((incF (K := K) R hM hNM).restrictScalars A).comp (O K R N).val) (O K R M)
    (fun x => x.2.map ((incF (K := K) R hM hNM).restrictScalars A))

omit [IsDomain A] [IsFractionRing A K] in
@[simp] theorem incO_val {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (x : O K R N) :
    ((incO (K := K) R hM hNM x : O K R M) : F K R M) = incF (K := K) R hM hNM x := rfl

omit [IsDomain A] [IsFractionRing A K] [Algebra A K] [IsScalarTower A K Ω] in
theorem incF_injective {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) :
    Function.Injective (incF (K := K) R hM hNM) := (incF (K := K) R hM hNM).injective

omit [IsDomain A] [IsFractionRing A K] in
theorem incO_injective {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) :
    Function.Injective (incO (K := K) R hM hNM) := fun _ _ h =>
  Subtype.ext (incF_injective R hM hNM (congrArg Subtype.val h))

/-- The inclusion `F_N → F_M` commutes with the actions. -/
theorem incF_restrictF {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (σ : Ω ≃ₐ[K] Ω) (x : F K R N) :
    incF (K := K) R hM hNM (restrictF R σ N x) = restrictF R σ M (incF (K := K) R hM hNM x) :=
  Subtype.ext (by simp only [incF_coe, restrictF_apply_coe])

/-- The inclusion `O_N → O_M` commutes with the actions. -/
theorem incO_restrictO {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (σ : Ω ≃ₐ[K] Ω) (x : O K R N) :
    incO (K := K) R hM hNM (restrictO R σ N x) = restrictO R σ M (incO (K := K) R hM hNM x) :=
  Subtype.ext (by rw [incO_val, restrictO_apply_val, restrictO_apply_val, incO_val, incF_restrictF])

/-- The inclusion sends `ζ_N(σ)` to `ζ_M(σ)^(M/N)`. -/
theorem incF_zeta {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) (σ : Ω ≃ₐ[K] Ω) :
    incF (K := K) R hM hNM (zeta R N σ) = zeta R M σ ^ (M / N) := by
  apply Subtype.ext
  simp only [incF_coe, zeta_coe, IntermediateField.coe_pow]
  rw [← R.compat N M hM hNM, map_pow, div_pow]

omit [IsDomain A] [IsFractionRing A K] [Algebra A K] [IsScalarTower A K Ω] in
/-- The inclusion sends the prescribed root `r_N` to `r_M^(M/N)`. -/
theorem incF_rF {N M : ℕ} (hM : 0 < M) (hNM : N ∣ M) :
    incF (K := K) R hM hNM (rF R N) = rF R M ^ (M / N) := by
  apply Subtype.ext
  rw [incF_coe, rF_coe, IntermediateField.coe_pow, rF_coe, R.compat N M hM hNM]

/-- Unit-level version: `O_N → O_M` sends `ζ_N(σ)` to `ζ_M(σ)^(M/N)`. -/
theorem incO_zetaUnit {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hNM : N ∣ M) (σ : Ω ≃ₐ[K] Ω) :
    Units.map (incO (K := K) R hM hNM : O K R N →* O K R M) (zetaUnit R hN σ) =
      zetaUnit R hM σ ^ (M / N) := by
  apply Units.ext; apply Subtype.ext
  simp only [Units.coe_map, MonoidHom.coe_coe, incO_val, zetaUnit_val, Units.val_pow_eq_pow_val,
    SubmonoidClass.coe_pow]
  exact incF_zeta R hM hNM σ

end Action

end GateAKernels.RadicalAction

#print axioms GateAKernels.RadicalAction.RadicalSystem
#print axioms GateAKernels.RadicalAction.F
#print axioms GateAKernels.RadicalAction.aut_algebraMap
#print axioms GateAKernels.RadicalAction.algebraMap_q0_ne_zero
#print axioms GateAKernels.RadicalAction.r_ne_zero
#print axioms GateAKernels.RadicalAction.phase_pow_eq_one
#print axioms GateAKernels.RadicalAction.r_mem_F
#print axioms GateAKernels.RadicalAction.rootOfUnity_mem_F
#print axioms GateAKernels.RadicalAction.aut_rootOfUnity
#print axioms GateAKernels.RadicalAction.aut_mem_F
#print axioms GateAKernels.RadicalAction.restrictF
#print axioms GateAKernels.RadicalAction.restrictF_apply_coe
#print axioms GateAKernels.RadicalAction.restrictF_symm
#print axioms GateAKernels.RadicalAction.restrictF_one
#print axioms GateAKernels.RadicalAction.restrictF_mul
#print axioms GateAKernels.RadicalAction.restrictF_inv
#print axioms GateAKernels.RadicalAction.restrictHomF
#print axioms GateAKernels.RadicalAction.O
#print axioms GateAKernels.RadicalAction.restrictO
#print axioms GateAKernels.RadicalAction.restrictO_apply_coe
#print axioms GateAKernels.RadicalAction.restrictO_apply_val
#print axioms GateAKernels.RadicalAction.restrictO_algebraMap
#print axioms GateAKernels.RadicalAction.algebraMap_O_coe
#print axioms GateAKernels.RadicalAction.restrictO_one
#print axioms GateAKernels.RadicalAction.restrictO_mul
#print axioms GateAKernels.RadicalAction.restrictO_inv
#print axioms GateAKernels.RadicalAction.restrictO_symm
#print axioms GateAKernels.RadicalAction.restrictHomO
#print axioms GateAKernels.RadicalAction.J
#print axioms GateAKernels.RadicalAction.J_map_le_of_algHom
#print axioms GateAKernels.RadicalAction.J_map_restrictO
#print axioms GateAKernels.RadicalAction.J_comap_restrictO
#print axioms GateAKernels.RadicalAction.rF
#print axioms GateAKernels.RadicalAction.rF_coe
#print axioms GateAKernels.RadicalAction.rF_ne_zero
#print axioms GateAKernels.RadicalAction.zeta
#print axioms GateAKernels.RadicalAction.zeta_coe
#print axioms GateAKernels.RadicalAction.zeta_pow
#print axioms GateAKernels.RadicalAction.zeta_ne_zero
#print axioms GateAKernels.RadicalAction.restrictF_rF
#print axioms GateAKernels.RadicalAction.aut_r_eq
#print axioms GateAKernels.RadicalAction.zeta_mul
#print axioms GateAKernels.RadicalAction.zeta_one
#print axioms GateAKernels.RadicalAction.zeta_isIntegral
#print axioms GateAKernels.RadicalAction.zeta_inv_isIntegral
#print axioms GateAKernels.RadicalAction.zetaUnit
#print axioms GateAKernels.RadicalAction.zetaUnit_val
#print axioms GateAKernels.RadicalAction.zetaUnit_inv_val
#print axioms GateAKernels.RadicalAction.zetaUnit_pow
#print axioms GateAKernels.RadicalAction.zetaUnit_mul
#print axioms GateAKernels.RadicalAction.zetaUnit_one
#print axioms GateAKernels.RadicalAction.F_le
#print axioms GateAKernels.RadicalAction.incF
#print axioms GateAKernels.RadicalAction.incF_coe
#print axioms GateAKernels.RadicalAction.incO
#print axioms GateAKernels.RadicalAction.incO_val
#print axioms GateAKernels.RadicalAction.incF_injective
#print axioms GateAKernels.RadicalAction.incO_injective
#print axioms GateAKernels.RadicalAction.incF_restrictF
#print axioms GateAKernels.RadicalAction.incO_restrictO
#print axioms GateAKernels.RadicalAction.incF_zeta
#print axioms GateAKernels.RadicalAction.incF_rF
#print axioms GateAKernels.RadicalAction.incO_zetaUnit
