import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Combinatorial Čech kernels for the split bi-infinite nodal chain

Lean leaves for the derivation in `GateA_NodalChain_PicMarking.md`. Every statement here is
about explicit Čech cochain data for the cover `{U_i}` of the special fibre: the members are
indexed by `i : ℤ`, the only nonempty overlaps are `U_i ∩ U_{i+1}`, and there are no triple
overlaps. Nothing here assumes a Picard-group theorem. The geometric inputs used to *read*
the models (units of the rings, monomial bases) are stated in the docstrings and proved in the
markdown file.

* `pathPotential`, `pathPotential_succ`, `eq_const_of_succ_eq`: explicit recursion along the
  infinite path. Every `b : ℤ → G` equals `a (i+1) / a i` for some `a`, and `a` is unique up
  to a constant. No convergence condition at either end.
* `cechCoboundary`, `multidegree`, `range_cechCoboundary_eq_ker_multidegree`,
  `picModelEquiv`: the multiplicative Čech `H¹` of the chain with units `kˣ` on the node
  charts and `kˣ × y^ℤ` on the overlaps is `∏_{i ∈ ℤ} ℤ`, via the multidegree.
* `ker_cechCoboundary`: the units `H⁰` is the constants.
* `cycle_solvable_iff`: for an `n`-cycle the same equation is solvable iff
  `∏ b_i = 1`. This is the extra multiplicative parameter of the finite cycle.
* `resY`, `resX`, `cech_H1_vanishes`, `cech_H0_const`: the additive Čech complex of `O` on
  the special fibre, with Laurent splitting. `H¹ = 0` and `H⁰ = k`.
* `marking_scalar_unique`, `marking_no_unit_solution`, `marking_residual_root`: the scalar
  ambiguity left after the multidegree, and how a marked section fixes it.
-/



namespace GateAKernels.NodalChain

open Finset

section PathRecursion

variable {G : Type*} [CommGroup G]

/-- Explicit potential along the infinite path: `a 0 = 1`, `a (i+1) = b i * a i`, by
recursion to the right for `i ≥ 0` and to the left for `i < 0`. -/
def pathPotential (b : ℤ → G) : ℤ → G
  | Int.ofNat n => ∏ j ∈ range n, b j
  | Int.negSucc n => (∏ j ∈ range (n + 1), b (-(j : ℤ) - 1))⁻¹

theorem pathPotential_zero (b : ℤ → G) : pathPotential b 0 = 1 := by
  simp [pathPotential]

theorem pathPotential_succ (b : ℤ → G) (i : ℤ) :
    pathPotential b (i + 1) = b i * pathPotential b i := by
  rcases i with n | n
  · change pathPotential b (Int.ofNat (n + 1)) = b n * pathPotential b (Int.ofNat n)
    simp only [pathPotential, prod_range_succ]
    rw [mul_comm]
  · rcases n with _ | m
    · simp [pathPotential]
    · have h1 : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [h1]
      have h2 : b (-((m + 1 : ℕ) : ℤ) - 1) = b (Int.negSucc (m + 1)) := by
        congr 1
      change (∏ j ∈ range (m + 1), b (-(j : ℤ) - 1))⁻¹ =
        b (Int.negSucc (m + 1)) * (∏ j ∈ range (m + 1 + 1), b (-(j : ℤ) - 1))⁻¹
      rw [prod_range_succ _ (m + 1), h2, mul_inv, mul_left_comm, mul_inv_cancel, mul_one]

/-- The potential solves `a (i+1) = b i * a i` for every `i : ℤ`. -/
theorem exists_path_potential (b : ℤ → G) :
    ∃ a : ℤ → G, a 0 = 1 ∧ ∀ i, a (i + 1) = b i * a i :=
  ⟨pathPotential b, pathPotential_zero b, pathPotential_succ b⟩

/-- A function on `ℤ` with `a (i+1) = a i` for all `i` is constant. -/
theorem eq_const_of_succ_eq {α : Type*} (a : ℤ → α) (h : ∀ i, a (i + 1) = a i) (i : ℤ) :
    a i = a 0 := by
  induction i using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [h, ih]
  | pred n ih => rw [← ih, ← h (-(n : ℤ) - 1)]; ring_nf

/-- Two solutions of `a (i+1) = b i * a i` differ by a constant. -/
theorem path_potential_unique (b a a' : ℤ → G) (ha : ∀ i, a (i + 1) = b i * a i)
    (ha' : ∀ i, a' (i + 1) = b i * a' i) : ∃ g : G, ∀ i, a' i = g * a i := by
  refine ⟨a' 0 / a 0, fun i => ?_⟩
  have := eq_const_of_succ_eq (fun i => a' i / a i) (fun i => by
    simp only [ha, ha']; exact mul_div_mul_left_eq_div _ _ _) i
  rw [← this]; exact (div_mul_cancel _ _).symm

end PathRecursion

section PicModel

variable (G : Type*) [CommGroup G]

/-- Čech coboundary from `0`-cochains to `1`-cochains. A `0`-cochain is a unit on each node
chart `U_i,0`, and these units are `kˣ`. A `1`-cochain is a unit on each overlap
`D(y_i) = Spec k[y_i^{±1}]`, and these units are `kˣ × y_i^ℤ`. Changing frames by
`e_i' = a_i e_i` multiplies `c_{i,i+1}` by `a_{i+1} / a_i` and leaves the `y`-exponent alone. -/
def cechCoboundary : (ℤ → G) →* (ℤ → G × Multiplicative ℤ) where
  toFun a i := (a (i + 1) / a i, 1)
  map_one' := by ext i <;> simp
  map_mul' a a' := by
    ext i
    · simp only [Pi.mul_apply, Prod.fst_mul]; exact mul_div_mul_comm _ _ _ _
    · simp

/-- Multidegree of a `1`-cochain: the `y_i`-exponent of `c_{i,i+1}`, which is
`deg (L|_{C_i})` under the section convention `s_i = c_{i,i+1} s_{i+1}`. -/
def multidegree : (ℤ → G × Multiplicative ℤ) →* (ℤ → Multiplicative ℤ) where
  toFun c i := (c i).2
  map_one' := rfl
  map_mul' _ _ := rfl

theorem multidegree_surjective : Function.Surjective (multidegree G) :=
  fun m => ⟨fun i => (1, m i), rfl⟩

/-- The coboundaries are exactly the cochains of multidegree zero. Surjectivity onto them is
the explicit recursion `pathPotential`. -/
theorem range_cechCoboundary_eq_ker_multidegree :
    (cechCoboundary G).range = (multidegree G).ker := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    rw [MonoidHom.mem_ker]; rfl
  · intro hc
    rw [MonoidHom.mem_ker] at hc
    refine ⟨pathPotential (fun i => (c i).1), ?_⟩
    funext i
    have h2 : (c i).2 = 1 := congrFun hc i
    ext
    · change pathPotential _ (i + 1) / pathPotential _ i = (c i).1
      rw [pathPotential_succ]; exact mul_div_cancel_right _ _
    · exact h2.symm

/-- The Čech model of `Pic(X_0)` (cover by node charts, no triple overlaps) is
`∏_{i ∈ ℤ} ℤ` via the multidegree. This is a full product, not a direct sum. -/
noncomputable def picModelEquiv :
    (ℤ → G × Multiplicative ℤ) ⧸ (cechCoboundary G).range ≃* (ℤ → Multiplicative ℤ) :=
  (QuotientGroup.quotientMulEquivOfEq (range_cechCoboundary_eq_ker_multidegree G)).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (multidegree_surjective G))

/-- Units `H⁰`: the kernel of the coboundary is the constant `0`-cochains. -/
theorem ker_cechCoboundary (a : ℤ → G) :
    cechCoboundary G a = 1 ↔ ∃ g : G, ∀ i, a i = g := by
  constructor
  · intro h
    refine ⟨a 0, eq_const_of_succ_eq a (fun i => ?_)⟩
    have := congrArg Prod.fst (congrFun h i)
    change a (i + 1) / a i = 1 at this
    exact div_eq_one.mp this
  · rintro ⟨g, hg⟩
    ext i <;> simp [cechCoboundary, hg]

end PicModel

section Cycle

variable {G : Type*} [CommGroup G]

theorem prod_shift_of_succ {a b : ℤ → G} (h : ∀ i, a (i + 1) = b i * a i) (i : ℤ) (n : ℕ) :
    a (i + n) = (∏ j ∈ range n, b (i + j)) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, show i + ((n + 1 : ℕ) : ℤ) = (i + n) + 1 by push_cast; ring, h, ih]
    simp only [mul_assoc]
    exact mul_left_comm _ _ _

/-- Finite cycle of length `n` (labels `ℤ / n`, encoded as `n`-periodic data on `ℤ`): the
coboundary equation is solvable by periodic `a` iff the monodromy `∏_{i<n} b_i` is `1`. So
the cokernel of the units coboundary is `G` (the extra multiplicative parameter), unlike the
infinite chain. -/
theorem cycle_solvable_iff (n : ℕ) (b : ℤ → G) (hb : ∀ i, b (i + n) = b i) :
    (∃ a : ℤ → G, (∀ i, a (i + n) = a i) ∧ ∀ i, a (i + 1) = b i * a i) ↔
      ∏ j ∈ range n, b j = 1 := by
  constructor
  · rintro ⟨a, hper, hrec⟩
    have := prod_shift_of_succ hrec 0 n
    rw [hper 0] at this
    simpa using this
  · intro hprod
    refine ⟨pathPotential b, fun i => ?_, pathPotential_succ b⟩
    have hconst := eq_const_of_succ_eq
      (fun i => pathPotential b (i + n) / pathPotential b i) (fun i => by
        rw [show i + 1 + (n : ℤ) = (i + n) + 1 by ring, pathPotential_succ,
          pathPotential_succ, hb]
        exact mul_div_mul_left_eq_div _ _ _) i
    have h0 := prod_shift_of_succ (pathPotential_succ b) 0 n
    simp only [zero_add, hprod, one_mul, pathPotential_zero] at h0 hconst
    rw [h0, div_one] at hconst
    exact div_eq_one.mp hconst

/-- Every value of the monodromy occurs (`n ≥ 1`), so the cycle's units cokernel is all of
`G`. -/
theorem cycle_monodromy_surjective (n : ℕ) (hn : 0 < n) (g : G) :
    ∃ b : ℤ → G, (∀ i, b (i + n) = b i) ∧ ∏ j ∈ range n, b j = g := by
  refine ⟨fun i => if i % n = 0 then g else 1, fun i => by simp, ?_⟩
  rw [prod_eq_single 0]
  · simp
  · intro j hj hj0
    have hj' : (j : ℤ) % n ≠ 0 := by
      have : (j : ℤ) < n := by exact_mod_cast mem_range.mp hj
      rw [Int.emod_eq_of_lt (by positivity) this]
      exact_mod_cast hj0
    simp [hj']
  · intro h; exact absurd (mem_range.mpr hn) h

end Cycle

section AdditiveCech

variable {k : Type*} [CommRing k]

/-- Index of `y^(n+1)` (respectively `x^(n+1) = y^(-(n+1))`) in the Laurent ring of an overlap. -/
def posIdx (n : ℕ) : ℤ := (n : ℤ) + 1
def negIdx (n : ℕ) : ℤ := -((n : ℤ) + 1)

theorem posIdx_injective : Function.Injective posIdx := fun a b h => by
  simp only [posIdx] at h; omega
theorem negIdx_injective : Function.Injective negIdx := fun a b h => by
  simp only [negIdx] at h; omega

/-- A function on the special-fibre chart `U_i,0 = Spec k[x_i,y_i]/(x_i y_i)`, written in the
monomial basis as `c + Σ px_n x^(n+1) + Σ qy_n y^(n+1)`. -/
abbrev NodeFn (k : Type*) [CommRing k] := k × (ℕ →₀ k) × (ℕ →₀ k)

/-- Restriction to `D(y_i)` (where `x_i = 0`), written in `k[y_i^{±1}] = (ℤ →₀ k)`. -/
noncomputable def resY (f : NodeFn k) : ℤ →₀ k :=
  Finsupp.single 0 f.1 + Finsupp.mapDomain posIdx f.2.2

/-- Restriction of a chart-`(i+1)` function to `D(x_{i+1})` (where `y_{i+1} = 0`) under
`x_{i+1} = y_i^{-1}`, in the same Laurent ring. -/
noncomputable def resX (f : NodeFn k) : ℤ →₀ k :=
  Finsupp.single 0 f.1 + Finsupp.mapDomain negIdx f.2.1

theorem resY_apply_pos (f : NodeFn k) (n : ℕ) : resY f (posIdx n) = f.2.2 n := by
  simp only [resY, Finsupp.add_apply, Finsupp.mapDomain_apply posIdx_injective,
    Finsupp.single_apply]
  rw [if_neg (by simp [posIdx]; omega), zero_add]
theorem resY_apply_zero (f : NodeFn k) : resY f 0 = f.1 := by
  simp only [resY, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨n, hn⟩; simp [posIdx] at hn; omega)]
  simp
theorem resY_apply_neg (f : NodeFn k) (n : ℕ) : resY f (negIdx n) = 0 := by
  simp only [resY, Finsupp.add_apply]
  rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨m, hm⟩; simp [posIdx, negIdx] at hm; omega)]
  simp [Finsupp.single_apply, negIdx]
  intro h
  omega
theorem resX_apply_neg (f : NodeFn k) (n : ℕ) : resX f (negIdx n) = f.2.1 n := by
  simp only [resX, Finsupp.add_apply, Finsupp.mapDomain_apply negIdx_injective,
    Finsupp.single_apply]
  rw [if_neg (by simp [negIdx]; omega), zero_add]
theorem resX_apply_zero (f : NodeFn k) : resX f 0 = f.1 := by
  simp only [resX, Finsupp.add_apply, Finsupp.single_eq_same]
  rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨n, hn⟩; simp [negIdx] at hn; omega)]
  simp
theorem resX_apply_pos (f : NodeFn k) (n : ℕ) : resX f (posIdx n) = 0 := by
  simp only [resX, Finsupp.add_apply]
  rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨m, hm⟩; simp [posIdx, negIdx] at hm; omega)]
  simp only [Finsupp.single_apply, posIdx, add_zero]
  rw [if_neg (by omega)]

theorem int_trichotomy_idx (m : ℤ) : (∃ n, m = posIdx n) ∨ m = 0 ∨ ∃ n, m = negIdx n := by
  rcases lt_trichotomy m 0 with h | h | h
  · right; right; exact ⟨(-m - 1).toNat, by simp [negIdx]; omega⟩
  · right; left; exact h
  · left; exact ⟨(m - 1).toNat, by simp [posIdx]; omega⟩

/-- Pull back a Laurent polynomial along an injective index map (coefficient extraction). -/
noncomputable def coeffsAlong (e : ℕ → ℤ) (he : Function.Injective e) (g : ℤ →₀ k) : ℕ →₀ k :=
  Finsupp.comapDomain e g he.injOn

/-- `H¹(X_0, O) = 0` for the Čech complex of the chain: every family of Laurent polynomials
`g_i` on the overlaps is `resX f_{i+1} - resY f_i`. The positive part of `g_i` goes into the
`y`-part of `f_i`, the negative part into the `x`-part of `f_{i+1}`, and the constant terms are
handled by the additive path recursion. -/
theorem cech_H1_vanishes (g : ℤ → (ℤ →₀ k)) :
    ∃ f : ℤ → NodeFn k, ∀ i, resX (f (i + 1)) - resY (f i) = g i := by
  let a : ℤ → k := fun i =>
    Multiplicative.toAdd (pathPotential (fun j => Multiplicative.ofAdd (g j 0)) i)
  have ha : ∀ i, a (i + 1) = g i 0 + a i := fun i => by
    simp only [a, pathPotential_succ]; rfl
  refine ⟨fun j => (a j, coeffsAlong negIdx negIdx_injective (g (j - 1)),
    -coeffsAlong posIdx posIdx_injective (g j)), fun i => ?_⟩
  ext m
  rw [Finsupp.sub_apply]
  rcases int_trichotomy_idx m with ⟨n, rfl⟩ | rfl | ⟨n, rfl⟩
  · rw [resX_apply_pos, resY_apply_pos]
    simp [coeffsAlong]
  · rw [resX_apply_zero, resY_apply_zero]
    show a (i + 1) - a i = g i 0
    rw [ha]; ring
  · rw [resX_apply_neg, resY_apply_neg]
    simp [coeffsAlong]

/-- `H⁰(X_0, O) = k` for the Čech complex: a compatible family of chart functions is one
constant `c`, with all `x`- and `y`-parts zero. -/
theorem cech_H0_const (f : ℤ → NodeFn k) (h : ∀ i, resX (f (i + 1)) = resY (f i)) :
    ∃ c : k, ∀ i, f i = (c, 0, 0) := by
  have hq : ∀ i n, (f i).2.2 n = 0 := fun i n => by
    have := congrArg (fun g => g (posIdx n)) (h i)
    simp only [resX_apply_pos, resY_apply_pos] at this
    exact this.symm
  have hp : ∀ i n, (f i).2.1 n = 0 := fun i n => by
    have := congrArg (fun g => g (negIdx n)) (h (i - 1))
    simp only [sub_add_cancel, resX_apply_neg, resY_apply_neg] at this
    exact this
  have hc : ∀ i, (f (i + 1)).1 = (f i).1 := fun i => by
    have := congrArg (fun g => g 0) (h i)
    simpa only [resX_apply_zero, resY_apply_zero] using this
  refine ⟨(f 0).1, fun i => ?_⟩
  ext n
  · exact eq_const_of_succ_eq (fun i => (f i).1) hc i
  · exact hp i n
  · exact hq i n

end AdditiveCech

section Marking

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A marked section `σ` with zero annihilator (any nonzero section of a line bundle on the
flat formal chain over the DVR `R`) fixes the scalar: `λ • σ = λ' • σ` forces `λ = λ'`. -/
theorem marking_scalar_unique (σ : M) (hσ : ∀ r : R, r • σ = 0 → r = 0) {l l' : R}
    (h : l • σ = l' • σ) : l = l' :=
  sub_eq_zero.mp (hσ _ (by rw [sub_smul, h, sub_self]))

/-- Existence is not automatic: if `φ(σ_n^{⊗n}) = π • σ₁` with `π` a non-unit, no rescaling
of `φ` by a unit sends `σ_n^{⊗n}` to `σ₁`. -/
theorem marking_no_unit_solution (σ : M) (hσ : ∀ r : R, r • σ = 0 → r = 0) (p : R)
    (hp : ¬ IsUnit p) (u : Rˣ) : (u : R) • (p • σ) ≠ σ := by
  intro h
  apply hp
  have : (u : R) * p = 1 := marking_scalar_unique σ hσ (by rw [mul_smul, h, one_smul])
  exact ⟨⟨p, u, by rw [mul_comm]; exact this, this⟩, rfl⟩

/-- Residual root ambiguity: once the isomorphism `φ` and the marked section are fixed,
rescaling `σ_n` by a unit `ν` keeps the marking equation iff `ν^n = 1`, i.e. `ν ∈ μ_n(R)`. -/
theorem marking_residual_root (σ : M) (hσ : ∀ r : R, r • σ = 0 → r = 0) (n : ℕ) (ν : R) :
    ν ^ n • σ = σ ↔ ν ^ n = 1 := by
  constructor
  · intro h; exact marking_scalar_unique σ hσ (by rw [h, one_smul])
  · intro h; rw [h, one_smul]

end Marking

end GateAKernels.NodalChain

/- Local4.32 audit targets. This is ONLY a cochain model, not actual source Pic/formal lifting. -/
#print axioms GateAKernels.NodalChain.pathPotential_succ
#print axioms GateAKernels.NodalChain.exists_path_potential
#print axioms GateAKernels.NodalChain.path_potential_unique
#print axioms GateAKernels.NodalChain.range_cechCoboundary_eq_ker_multidegree
#print axioms GateAKernels.NodalChain.picModelEquiv
#print axioms GateAKernels.NodalChain.ker_cechCoboundary
#print axioms GateAKernels.NodalChain.cycle_solvable_iff
#print axioms GateAKernels.NodalChain.cech_H1_vanishes
#print axioms GateAKernels.NodalChain.cech_H0_const
#print axioms GateAKernels.NodalChain.marking_scalar_unique
#print axioms GateAKernels.NodalChain.marking_no_unit_solution
#print axioms GateAKernels.NodalChain.marking_residual_root
