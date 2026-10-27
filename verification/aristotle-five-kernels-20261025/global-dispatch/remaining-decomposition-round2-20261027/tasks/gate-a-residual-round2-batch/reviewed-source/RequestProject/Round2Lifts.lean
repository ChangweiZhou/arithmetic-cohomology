module

public import Mathlib

/-!
# Gate A residual round 2, Part 3: graded-cover liftgroup and honest lifts (checked kernels)

Kernel namespace `GateAKernels.Round2.Lifts`.

## 1. The genuine graded-cover liftgroup over a semilinear base action (trivialized line)
`G` acts on the commutative ring `A` by ring automorphisms (the *semilinear base action*:
coefficients and geometry together).  Line `L = A·e` (local frame), Cartier section
`s ∈ A` of `L^N`.  A grading-preserving marked automorphism over `g` acts on the degree-one summand
by `e ↦ c e` (`c ∈ Aˣ`), and is marked iff `c^N s = g • s`.
* `Lift N s` : the subgroup `{(c, g) | c^N s = g • s}` of `Aˣ ⋊ G` (multiplication
  `(c,g)(c',g') = (c · g•c', g g')`) — no splitting, no supplied line action.
* `mem_ker_iff` : the kernel of the projection is `μ_N` (for `s` a non-zero-divisor).
* `mem_range_iff` : `g` lifts iff `g•s = c^N s` for a unit `c` (existence obstruction).
* `conj_kernel` : conjugating `(ζ,1)` by `(1,g)` gives `(g•ζ, 1)`: the kernel is **not central**
  when coefficients act cyclotomically.
* `proj_injective_one` : `N = 1`: the projection is injective (handled separately).

## 2. Degree-one extraction for the cyclic algebra `B = A[T]/(T^N - s)`
`T` is the degree-one generator (frame of `L^{-1}`), multiplication wraps through `s`.
* `extract` : a ring endomorphism of `B`, semilinear over `g` (`φ ∘ of = of ∘ (g•)`) with
  `φ T = c T`, forces `c^N s = g•s` (for `of` injective).
* `liftHom` / `liftHom_root` / `liftHom_of` : conversely every power datum `c^N s = g•s` gives
  such a `φ`;  `liftHom_unique` : it is unique;  `liftHom_comp` : composition corresponds to the
  liftgroup law `(c,g)(c',g') = (c · g•c', gg')`.

## 3. The chain: multipliers, forced factors, gluing cocycle, power law
In a commutative group (units), with `q_N ↦ ζ q_N`, `x_i ↦ δ ζ^i x_i`, `y_i ↦ δ⁻¹ ζ^(1-i) y_i`:
* `node_compat` : `x_i y_i ↦ ζ x_i y_i` (consistent with `x_i y_i = q_N`).
* `multiplier_pos` / `multiplier_neg` : `f_i ↦ ζ^(1+i-i²) δ^(-(2i+1)) f_i` for both local equations.
* `forced_ratio` : forced factors `c_i = ζ^(i²-i-1) δ^(2i+1)` have adjacent ratio `δ² ζ^(2i)`;
  `forced_ratio_T2` : this is the square of the degree-one toric ratio `δ ζ^i` (matching `T_N²`).
* `forced_cocycle` / `forced_inv` : the forced factors form a semilinear cocycle (group law and
  inverse) for the composition `(ζ,δ)(ζ',δ') = (ζ σ(ζ'), δ σ(δ'))`.
* `forced_baseline` : `ζ = ε`, `δ = α₀`, `ε² = α₀² = 1` gives `c_i = ε α₀ = χ` for every `i`.
* `ratio_cocycle`, `ratio_power_law`, `ratio_mu2N`, `ratio_muN_ker` : for two semilinear line
  actions (inherited graded and canonical section-preserving) over the same liftgroup, the ratio is
  a cocycle; with the power compatibilities `a_N^(N/M) = a_M` and `a_1 = χ`: `a_N^N = χ`,
  `a_N^(2N) = 1`, and `a_N^N = 1` on `ker χ`.
-/

@[expose] public section

namespace GateAKernels.Round2.Lifts

/-! ## 1. The liftgroup -/

section LiftGroup

variable {G A : Type*} [Group G] [CommRing A] [MulSemiringAction G A]

/-- The action of `G` on units `Aˣ`, induced by the ring automorphisms. -/
def unitsAut : G →* MulAut Aˣ where
  toFun g := Units.mapEquiv (MulSemiringAction.toRingEquiv G A g).toMulEquiv
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul]

@[simp] theorem unitsAut_apply (g : G) (c : Aˣ) :
    ((unitsAut g c : Aˣ) : A) = g • (c : A) := rfl

/-- The graded-cover liftgroup: pairs `(c, g)` with `c^N s = g • s`. -/
def Lift (N : ℕ) (s : A) : Subgroup (Aˣ ⋊[unitsAut] G) where
  carrier := {x | (x.left : A) ^ N * s = x.right • s}
  one_mem' := by simp
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      Units.val_mul, unitsAut_apply] at hx hy ⊢
    rw [mul_smul, ← hy, smul_mul', smul_pow', ← hx]
    ring
  inv_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
      unitsAut_apply] at hx ⊢
    have h := congrArg (fun a => x.right⁻¹ • a) hx
    simp only [smul_mul', smul_pow', inv_smul_smul] at h
    have hu : (x.right⁻¹ • (x.left : A)) * (x.right⁻¹ • ((x.left⁻¹ : Aˣ) : A)) = 1 := by
      rw [← smul_mul', Units.mul_inv, smul_one]
    calc (x.right⁻¹ • ((x.left⁻¹ : Aˣ) : A)) ^ N * s
        = (x.right⁻¹ • ((x.left⁻¹ : Aˣ) : A)) ^ N * ((x.right⁻¹ • (x.left : A)) ^ N *
            (x.right⁻¹ • s)) := by rw [h]
      _ = ((x.right⁻¹ • (x.left : A)) * (x.right⁻¹ • ((x.left⁻¹ : Aˣ) : A))) ^ N *
            (x.right⁻¹ • s) := by ring
      _ = x.right⁻¹ • s := by rw [hu, one_pow, one_mul]

/-- The projection of the liftgroup to the base group. -/
def proj (N : ℕ) (s : A) : Lift (G := G) N s →* G :=
  (SemidirectProduct.rightHom).comp (Lift N s).subtype

/-- **Kernel `μ_N`**: for `s` a non-zero-divisor, `(c, g)` lies over `1` iff `g = 1` and `c^N = 1`. -/
theorem mem_ker_iff (N : ℕ) {s : A} (hs : s ∈ nonZeroDivisors A) (x : Lift (G := G) N s) :
    proj N s x = 1 ↔ x.1.right = 1 ∧ (x.1.left : A) ^ N = 1 := by
  constructor
  · intro h
    have hr : x.1.right = 1 := h
    refine ⟨hr, ?_⟩
    have hx := x.2
    change (x.1.left : A) ^ N * s = x.1.right • s at hx
    rw [hr, one_smul] at hx
    have : ((x.1.left : A) ^ N - 1) * s = 0 := by rw [sub_mul, hx, one_mul, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 _ (by rw [mul_comm]; exact this))
  · rintro ⟨hr, -⟩
    exact hr

/-- **Existence obstruction**: `g` lifts iff `g • s = c^N s` for some unit `c`. -/
theorem mem_range_iff (N : ℕ) (s : A) (g : G) :
    g ∈ (proj N s).range ↔ ∃ c : Aˣ, (c : A) ^ N * s = g • s := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.1.left, x.2⟩
  · rintro ⟨c, hc⟩
    exact ⟨⟨⟨c, g⟩, hc⟩, rfl⟩

/-- **Non-centrality**: `(1,g) (ζ,1) (1,g)⁻¹ = (g•ζ, 1)`. -/
theorem conj_kernel (g : G) (ζ : Aˣ) :
    (SemidirectProduct.inr g * SemidirectProduct.inl ζ * (SemidirectProduct.inr g)⁻¹ :
      Aˣ ⋊[unitsAut] G) = SemidirectProduct.inl (unitsAut g ζ) := by
  rw [SemidirectProduct.inl_aut, map_inv]

/-- **`N = 1`**: the projection is injective (for `s` a non-zero-divisor). -/
theorem proj_injective_one {s : A} (hs : s ∈ nonZeroDivisors A) :
    Function.Injective (proj (G := G) 1 s) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨hr, hl⟩ := (mem_ker_iff 1 hs x).mp hx
  apply Subtype.ext
  apply SemidirectProduct.ext
  · rw [pow_one] at hl; exact Units.ext hl
  · exact hr

end LiftGroup

/-! ## 2. Degree-one extraction for the cyclic algebra `A[T]/(T^N - s)` -/

section Extraction

open Polynomial

variable {G A : Type*} [Group G] [CommRing A] [MulSemiringAction G A]

/-- The cyclic relation `T^N - s` (multiplication wrapping through the section `s`). -/
noncomputable def cycPoly (N : ℕ) (s : A) : A[X] := X ^ N - C s

theorem eval₂_cycPoly {S : Type*} [CommRing S] (N : ℕ) (s : A) (i : A →+* S) (x : S) :
    (cycPoly N s).eval₂ i x = x ^ N - i s := by
  simp [cycPoly]

theorem root_pow (N : ℕ) (s : A) :
    AdjoinRoot.root (cycPoly N s) ^ N = AdjoinRoot.of (cycPoly N s) s := by
  have h := AdjoinRoot.eval₂_root (cycPoly N s)
  simp only [cycPoly, eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.mp h

theorem of_injective [IsDomain A] {N : ℕ} (hN : 0 < N) (s : A) :
    Function.Injective (AdjoinRoot.of (cycPoly N s)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (by
    rw [cycPoly, degree_X_pow_sub_C hN]; exact_mod_cast hN.ne')

/-- **Extraction of the degree-one summand**: a semilinear (over `g`) ring endomorphism acting on
the degree-one generator by `T ↦ c T` forces the power datum `c^N s = g • s`. -/
theorem extract {N : ℕ} {s : A} (g : G)
    (φ : AdjoinRoot (cycPoly N s) →+* AdjoinRoot (cycPoly N s))
    (hφ : ∀ a, φ (AdjoinRoot.of _ a) = AdjoinRoot.of _ (g • a)) (c : A)
    (hc : φ (AdjoinRoot.root _) = AdjoinRoot.of _ c * AdjoinRoot.root _)
    (hinj : Function.Injective (AdjoinRoot.of (cycPoly N s))) :
    c ^ N * s = g • s := by
  apply hinj
  rw [map_mul, map_pow, ← root_pow, ← mul_pow, ← hc, ← map_pow, root_pow, hφ]

/-- **Construction from power data**: `c^N s = g • s` gives the semilinear graded endomorphism. -/
noncomputable def liftHom {N : ℕ} {s : A} (g : G) (c : A) (hc : c ^ N * s = g • s) :
    AdjoinRoot (cycPoly N s) →+* AdjoinRoot (cycPoly N s) :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp (MulSemiringAction.toRingHom G A g))
    (AdjoinRoot.of _ c * AdjoinRoot.root _) (by
      rw [eval₂_cycPoly, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, mul_pow,
        root_pow, ← map_pow, ← map_mul, hc, sub_self])

theorem liftHom_of {N : ℕ} {s : A} (g : G) (c : A) (hc : c ^ N * s = g • s) (a : A) :
    liftHom g c hc (AdjoinRoot.of _ a) = AdjoinRoot.of _ (g • a) := by
  simp [liftHom]

theorem liftHom_root {N : ℕ} {s : A} (g : G) (c : A) (hc : c ^ N * s = g • s) :
    liftHom g c hc (AdjoinRoot.root _) = AdjoinRoot.of _ c * AdjoinRoot.root _ := by
  simp [liftHom]

/-- Uniqueness: the graded marked endomorphism is determined by `(g, c)`. -/
theorem liftHom_unique {N : ℕ} {s : A} (g : G) (c : A) (hc : c ^ N * s = g • s)
    (φ : AdjoinRoot (cycPoly N s) →+* AdjoinRoot (cycPoly N s))
    (hφ : ∀ a, φ (AdjoinRoot.of _ a) = AdjoinRoot.of _ (g • a))
    (hφr : φ (AdjoinRoot.root _) = AdjoinRoot.of _ c * AdjoinRoot.root _) :
    φ = liftHom g c hc := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [hφ, liftHom_of]
  · rw [hφr, liftHom_root]

/-- Composition of graded marked endomorphisms is the liftgroup law
`(c, g)(c', g') = (c · g•c', g g')`. -/
theorem liftHom_comp {N : ℕ} {s : A} (g g' : G) (c c' : A) (hc : c ^ N * s = g • s)
    (hc' : c' ^ N * s = g' • s) (hcc : (c * g • c') ^ N * s = (g * g') • s) :
    (liftHom g c hc).comp (liftHom g' c' hc') = liftHom (g * g') (c * g • c') hcc := by
  apply AdjoinRoot.ringHom_ext
  · ext a; simp [liftHom_of, mul_smul]
  · simp only [RingHom.coe_comp, Function.comp_apply, liftHom_root, map_mul, liftHom_of]
    ring

end Extraction

/-! ## 3. The chain: multipliers, forced factors, gluing, power law -/

section Chain

variable {Γ : Type*} [CommGroup Γ]

/-- Node compatibility: `x_i ↦ δ ζ^i x_i`, `y_i ↦ δ⁻¹ ζ^(1-i) y_i` sends `x_i y_i ↦ ζ x_i y_i`,
consistent with `x_i y_i = q_N ↦ ζ q_N`. -/
theorem node_compat (ζ δ x y : Γ) (i : ℤ) :
    (δ * ζ ^ i * x) * (δ⁻¹ * ζ ^ (1 - i) * y) = ζ * (x * y) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow, ofMul_inv]
  module

/-- The multiplier `ζ^(1+i-i²) δ^(-(2i+1))`. -/
def multiplier (ζ δ : Γ) (i : ℤ) : Γ := ζ ^ (1 + i - i ^ 2) * δ ^ (-(2 * i + 1))

/-- The forced line factor `ζ^(i²-i-1) δ^(2i+1)`. -/
def forced (ζ δ : Γ) (i : ℤ) : Γ := ζ ^ (i ^ 2 - i - 1) * δ ^ (2 * i + 1)

/-- Local equation `f_i = q_N^(i²) y_i^(2i+1)` (`i ≥ 0`) transforms by the multiplier. -/
theorem multiplier_pos (ζ δ q y : Γ) (i : ℤ) :
    (ζ * q) ^ (i ^ 2) * (δ⁻¹ * ζ ^ (1 - i) * y) ^ (2 * i + 1) =
      multiplier ζ δ i * (q ^ (i ^ 2) * y ^ (2 * i + 1)) := by
  unfold multiplier
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow, ofMul_inv]
  module

/-- Local equation `f_i = q_N^((i+1)²) x_i^(-(2i+1))` (`i < 0`) transforms by the same multiplier. -/
theorem multiplier_neg (ζ δ q x : Γ) (i : ℤ) :
    (ζ * q) ^ ((i + 1) ^ 2) * (δ * ζ ^ i * x) ^ (-(2 * i + 1)) =
      multiplier ζ δ i * (q ^ ((i + 1) ^ 2) * x ^ (-(2 * i + 1))) := by
  unfold multiplier
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow]
  module

/-- The forced factor is the inverse of the multiplier (section-preserving). -/
theorem forced_mul_multiplier (ζ δ : Γ) (i : ℤ) : forced ζ δ i * multiplier ζ δ i = 1 := by
  unfold forced multiplier
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow, ofMul_one]
  module

/-- **Adjacent ratio** `c_(i+1) = c_i · δ² ζ^(2i)`. -/
theorem forced_ratio (ζ δ : Γ) (i : ℤ) : forced ζ δ (i + 1) = forced ζ δ i * (δ ^ 2 * ζ ^ (2 * i)) := by
  unfold forced
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow, ofMul_pow]
  module

/-- The adjacent ratio is the square of the degree-one toric ratio `δ ζ^i` (matching `T_N²`). -/
theorem forced_ratio_T2 (ζ δ : Γ) (i : ℤ) : (δ * ζ ^ i) ^ 2 = δ ^ 2 * ζ ^ (2 * i) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow, ofMul_pow]
  module

/-- **Semilinear cocycle (group law)** for `(ζ,δ)(ζ',δ') = (ζ σ(ζ'), δ σ(δ'))`. -/
theorem forced_cocycle (σ : Γ →* Γ) (ζ δ ζ' δ' : Γ) (i : ℤ) :
    forced (ζ * σ ζ') (δ * σ δ') i = forced ζ δ i * σ (forced ζ' δ' i) := by
  unfold forced
  simp only [map_mul, map_zpow]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_zpow]
  module

theorem forced_one (i : ℤ) : forced (1 : Γ) 1 i = 1 := by simp [forced]

/-- **Inverse**: if `(ζ,δ)(ζ',δ') = (1,1)` then the factors are mutually inverse. -/
theorem forced_inv (σ : Γ →* Γ) (ζ δ ζ' δ' : Γ) (h1 : ζ * σ ζ' = 1) (h2 : δ * σ δ' = 1)
    (i : ℤ) : forced ζ δ i * σ (forced ζ' δ' i) = 1 := by
  rw [← forced_cocycle, h1, h2, forced_one]

/-- **Doubled baseline**: `ζ = ε`, `δ = α₀`, `ε² = α₀² = 1` gives `c_i = ε α₀ = χ` for all `i`. -/
theorem forced_baseline (ε α : Γ) (hε : ε ^ 2 = 1) (hα : α ^ 2 = 1) (i : ℤ) :
    forced ε α i = ε * α := by
  unfold forced
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self i
  have e1 : i ^ 2 - i - 1 = 2 * k - 1 := by linear_combination hk
  have hε' : ε ^ (2 : ℤ) = 1 := by exact_mod_cast hε
  have hα' : α ^ (2 : ℤ) = 1 := by exact_mod_cast hα
  have hεinv : ε⁻¹ = ε := by
    rw [inv_eq_iff_mul_eq_one, ← sq, hε]
  rw [e1, zpow_sub, zpow_mul, hε', one_zpow, one_mul, zpow_one, hεinv, zpow_add, zpow_mul, hα',
    one_zpow, one_mul, zpow_one]

/-- **Gluing**: with `τ = f_i e_i = f_(i+1) e_(i+1)` (so `e_(i+1) = g_i e_i`, `f_i = g_i f_(i+1)`),
the section-preserving factors `c_i = f_i / ρ(f_i)` satisfy the overlap condition
`c_(i+1) g_i = ρ(g_i) c_i`, so they glue to a semilinear line isomorphism. -/
theorem glue_condition (ρ : Γ →* Γ) (f g : ℤ → Γ) (hfg : ∀ i, f i = g i * f (i + 1)) (i : ℤ) :
    (f (i + 1) / ρ (f (i + 1))) * g i = ρ (g i) * (f i / ρ (f i)) := by
  rw [hfg i, map_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Group law of the glued section-preserving isomorphisms: `c(hh') = c(h) · ρ_h(c(h'))`. -/
theorem canonical_cocycle (ρ ρ' : Γ →* Γ) (f : Γ) :
    f / (ρ.comp ρ') f = (f / ρ f) * ρ (f / ρ' f) := by
  simp only [MonoidHom.coe_comp, Function.comp_apply, map_div]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Power-map compatibility of the canonical factors: if `f_N^d = β(f_M)` and `ρ` commutes with the
pullback `β`, then `c_N^d = β(c_M)`. -/
theorem canonical_power_compat (ρN ρM β : Γ →* Γ) (hcomm : ∀ x, ρN (β x) = β (ρM x))
    (fN fM : Γ) (d : ℕ) (hf : fN ^ d = β fM) :
    (fN / ρN fN) ^ d = β (fM / ρM fM) := by
  rw [div_pow, ← map_pow, hf, hcomm, map_div]

end Chain

/-! ### Ratio of the two lifts and the power law -/

section Ratio

variable {H Γ : Type*} [Group H] [CommGroup Γ] [MulDistribMulAction H Γ]

/-- A semilinear line action over `H` on a trivialized line: a crossed homomorphism. -/
def IsCocycle (m : H → Γ) : Prop := ∀ g h, m (g * h) = m g * g • m h

/-- The ratio of two semilinear actions over the same group is a cocycle. -/
theorem ratio_cocycle {m₁ m₂ : H → Γ} (h₁ : IsCocycle m₁) (h₂ : IsCocycle m₂) :
    IsCocycle (fun g => m₁ g / m₂ g) := by
  intro g h
  simp only
  rw [h₁, h₂, smul_div']
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Power compatibility of the ratio from that of both actions. -/
theorem ratio_power_compat {m₁N m₂N m₁M m₂M : Γ} (d : ℕ) (h₁ : m₁N ^ d = m₁M)
    (h₂ : m₂N ^ d = m₂M) : (m₁N / m₂N) ^ d = m₁M / m₂M := by
  rw [div_pow, h₁, h₂]

omit [Group H] [MulDistribMulAction H Γ] in
/-- **Power law**: with `a_N^(N/M) = a_M` and `a_1 = χ`, one gets `a_N^N = χ`. -/
theorem ratio_power_law (a : ℕ → H → Γ) (χ : H → Γ)
    (hcompat : ∀ M N, 0 < M → M ∣ N → ∀ g, a N g ^ (N / M) = a M g) (h1 : ∀ g, a 1 g = χ g)
    (N : ℕ) (g : H) : a N g ^ N = χ g := by
  have := hcompat 1 N one_pos (one_dvd N) g
  rwa [Nat.div_one, h1] at this

omit [Group H] [MulDistribMulAction H Γ] in
/-- `a_N ∈ μ_(2N)` when `χ² = 1`. -/
theorem ratio_mu2N (a : ℕ → H → Γ) (χ : H → Γ)
    (hcompat : ∀ M N, 0 < M → M ∣ N → ∀ g, a N g ^ (N / M) = a M g) (h1 : ∀ g, a 1 g = χ g)
    (hχ : ∀ g, χ g ^ 2 = 1) (N : ℕ) (g : H) : a N g ^ (2 * N) = 1 := by
  rw [mul_comm, pow_mul, ratio_power_law a χ hcompat h1, hχ]

omit [Group H] [MulDistribMulAction H Γ] in
/-- On `ker χ`, `a_N ∈ μ_N`. -/
theorem ratio_muN_ker (a : ℕ → H → Γ) (χ : H → Γ)
    (hcompat : ∀ M N, 0 < M → M ∣ N → ∀ g, a N g ^ (N / M) = a M g) (h1 : ∀ g, a 1 g = χ g)
    (N : ℕ) (g : H) (hg : χ g = 1) : a N g ^ N = 1 := by
  rw [ratio_power_law a χ hcompat h1, hg]

end Ratio

end GateAKernels.Round2.Lifts
