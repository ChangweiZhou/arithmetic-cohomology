module

public import RequestProject.Geometry.P1Cech
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Čech cohomology of `O(n) ⊗ M` on `ℙ¹_R`: explicit coefficient computation (G1–G3)

For the standard two-chart Čech complex `δ_n : M[x] e₀ × M[y] e∞ → M[x,x⁻¹] e₀`
(`RequestProject/Geometry/P1Cech.lean`, convention `e∞ = x^n e₀`) we prove, for **every** integer
`n`, every commutative ring `R` and every `R`-module `M`:

* `h0Equiv : H⁰ ≃ₗ[R] M^{(n+1)₊}`, `(f e₀, g e∞) ↦ (f_0, …, f_n)`; inverse `c ↦ (Σ c_i x^i e₀,
  Σ c_i y^{n-i} e∞)`, i.e. the basis `1, x, …, x^n` (`h0Basis_apply` for `M = R`);
* `h1Equiv : H¹ ≃ₗ[R] M^{(-n-1)₊}`, `[η] ↦ (η_{-1}, η_{-2}, …, η_{n+1})`; the basis of `H¹` is the
  classes of the negative Laurent monomials `x⁻¹, x⁻², …, x^{n+1}` (`h1Basis_apply`).

Here `(m)₊ = Int.toNat m`.  Hence (G1) `n ≥ 0`: `H⁰ ≃ R^{n+1}`, `H¹ = 0`; (G2) `n = -1`: both `0`;
(G3) `n ≤ -2`: `H⁰ = 0`, `H¹ ≃ R^{-n-1}`.  Independence and spanning are those of an actual
`Module.Basis` (`h0Basis`, `h1Basis`), not a rank count.

We also package the **finite free representative** `P_n = [M^{(n+1)₊} --0--> M^{(-n-1)₊}]` together
with the chain maps `ι : P_n → Č(O(n))` and `π : Č(O(n)) → P_n`; `π ∘ ι = id`, `π` induces the
isomorphisms `h0Equiv`, `h1Equiv` on cohomology, and `ι ∘ π` is chain homotopic to the identity via
the explicit homotopy `homotopyC` (`cech_deformation_retract`): `P_n` is a deformation retract of
the Čech complex.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.P1Cech

open ArithCoh.P1

/-- Rank of `H⁰(ℙ¹, O(n))`: `(n+1)₊`. -/
def h0rank (n : ℤ) : ℕ := (n + 1).toNat

/-- Rank of `H¹(ℙ¹, O(n))`: `(-n-1)₊`. -/
def h1rank (n : ℤ) : ℕ := (-n - 1).toNat

lemma lt_h0rank_iff (n : ℤ) (j : ℕ) : j < h0rank n ↔ (j : ℤ) ≤ n := by
  unfold h0rank; omega

lemma lt_h1rank_iff (n : ℤ) (i : ℕ) : i < h1rank n ↔ n < -1 - (i : ℤ) := by
  unfold h1rank; omega

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-! ### Degree 0 -/

/-- `π⁰ : C⁰ → M^{(n+1)₊}`, `(f, g) ↦ (f_0, …, f_n)`. -/
def h0CoordC (n : ℤ) : C0 M →ₗ[R] (Fin (h0rank n) → M) :=
  LinearMap.pi (fun i => Finsupp.lapply (i : ℕ) ∘ₗ LinearMap.fst R _ _)

/-- `ι⁰ : M^{(n+1)₊} → C⁰`, `c ↦ (Σ c_i x^i e₀, Σ c_i y^{n-i} e∞)`. -/
def h0SectionC (n : ℤ) : (Fin (h0rank n) → M) →ₗ[R] C0 M :=
  LinearMap.prod (∑ i : Fin (h0rank n), Finsupp.lsingle (i : ℕ) ∘ₗ LinearMap.proj i)
    (∑ i : Fin (h0rank n), Finsupp.lsingle (n.toNat - i) ∘ₗ LinearMap.proj i)

variable {R M}

@[simp] lemma h0CoordC_apply (n : ℤ) (s : C0 M) (i : Fin (h0rank n)) :
    h0CoordC R M n s i = s.1 i := rfl

lemma h0SectionC_apply (n : ℤ) (c : Fin (h0rank n) → M) :
    h0SectionC R M n c =
      (∑ i : Fin (h0rank n), Finsupp.single (i : ℕ) (c i),
        ∑ i : Fin (h0rank n), Finsupp.single (n.toNat - i) (c i)) := by
  simp [h0SectionC]

/-- `ι⁰` lands in the cocycles: `x^n (y^{n-i})|_{y = x⁻¹} = x^i`. -/
lemma h0SectionC_mem (n : ℤ) (c : Fin (h0rank n) → M) : h0SectionC R M n c ∈ H0 R M n := by
  rw [LinearMap.mem_ker, h0SectionC_apply, cechD_apply, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [resInf_single, res0_single, sub_eq_zero]
  congr 1
  have := (lt_h0rank_iff n i).1 i.2
  omega

/-- `π⁰ ∘ ι⁰ = id`. -/
lemma h0CoordC_h0SectionC (n : ℤ) (c : Fin (h0rank n) → M) :
    h0CoordC R M n (h0SectionC R M n c) = c := by
  funext i
  rw [h0CoordC_apply, h0SectionC_apply, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_apply, if_neg]
    intro h; exact hji (Fin.ext h)
  · simp

variable (R M)

/-- The coordinate map on global sections `H⁰ → M^{(n+1)₊}` (restriction of `π⁰`). -/
def h0Coord (n : ℤ) : H0 R M n →ₗ[R] (Fin (h0rank n) → M) := h0CoordC R M n ∘ₗ (H0 R M n).subtype

/-- The explicit global sections `ι⁰ : M^{(n+1)₊} → H⁰`. -/
def h0Section (n : ℤ) : (Fin (h0rank n) → M) →ₗ[R] H0 R M n :=
  (h0SectionC R M n).codRestrict _ (h0SectionC_mem n)

variable {R M}

lemma h0Coord_h0Section (n : ℤ) (c : Fin (h0rank n) → M) :
    h0Coord R M n (h0Section R M n c) = c :=
  h0CoordC_h0SectionC n c

/-- A global section is determined by its coefficients `f_0, …, f_n`. -/
lemma h0Coord_injective (n : ℤ) : Function.Injective (h0Coord R M n) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  rintro ⟨⟨f, g⟩, hs⟩ h0
  have hc : ∀ i : Fin (h0rank n), f i = 0 := fun i => congrFun h0 i
  have hf : ∀ j : ℕ, f j = 0 := by
    intro j
    by_cases hj : (j : ℤ) ≤ n
    · exact hc ⟨j, (lt_h0rank_iff n j).2 hj⟩
    · exact H0_fst_eq_zero hs (by omega)
  have hg : ∀ j : ℕ, g j = 0 := by
    intro j
    by_cases hj : (j : ℤ) ≤ n
    · rw [H0_snd_eq_fst hs hj]; exact hf _
    · exact H0_snd_eq_zero hs (by omega)
  rw [Submodule.mem_bot]
  apply Subtype.ext
  simp only [ZeroMemClass.coe_zero, Prod.mk_eq_zero]
  exact ⟨Finsupp.ext hf, Finsupp.ext hg⟩

variable (R M)

/-- **`H⁰(ℙ¹_R, O(n) ⊗ M) ≃ M^{(n+1)₊}`** through the coefficients `f_0, …, f_n`. -/
def h0Equiv (n : ℤ) : H0 R M n ≃ₗ[R] (Fin (h0rank n) → M) :=
  LinearEquiv.ofBijective (h0Coord R M n)
    ⟨h0Coord_injective n, fun c => ⟨h0Section R M n c, h0Coord_h0Section n c⟩⟩

variable {R M}

@[simp] lemma h0Equiv_apply (n : ℤ) (s : H0 R M n) (i : Fin (h0rank n)) :
    h0Equiv R M n s i = (s : C0 M).1 i := rfl

lemma h0Equiv_symm_apply (n : ℤ) (c : Fin (h0rank n) → M) :
    (h0Equiv R M n).symm c = h0Section R M n c := by
  rw [LinearEquiv.symm_apply_eq]
  exact (h0Coord_h0Section n c).symm

/-! ### Degree 1 -/

variable (R M)

/-- `π¹ : C¹ → M^{(-n-1)₊}`, `η ↦ (η_{-1}, η_{-2}, …, η_{n+1})`. -/
def h1CoordC (n : ℤ) : C1 M →ₗ[R] (Fin (h1rank n) → M) :=
  LinearMap.pi (fun i => Finsupp.lapply (-1 - (i : ℤ)))

/-- `ι¹ : M^{(-n-1)₊} → C¹`, `c ↦ Σ c_i x^{-1-i}`. -/
def h1LiftC (n : ℤ) : (Fin (h1rank n) → M) →ₗ[R] C1 M :=
  ∑ i : Fin (h1rank n), Finsupp.lsingle (-1 - (i : ℤ)) ∘ₗ LinearMap.proj i

variable {R M}

@[simp] lemma h1CoordC_apply (n : ℤ) (η : C1 M) (i : Fin (h1rank n)) :
    h1CoordC R M n η i = η (-1 - (i : ℤ)) := rfl

lemma h1LiftC_apply (n : ℤ) (c : Fin (h1rank n) → M) :
    h1LiftC R M n c = ∑ i : Fin (h1rank n), Finsupp.single (-1 - (i : ℤ)) (c i) := by
  simp [h1LiftC]

/-- `π¹ ∘ ι¹ = id`. -/
lemma h1CoordC_h1LiftC (n : ℤ) (c : Fin (h1rank n) → M) :
    h1CoordC R M n (h1LiftC R M n c) = c := by
  funext i
  rw [h1CoordC_apply, h1LiftC_apply, Finsupp.finset_sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    rw [Finsupp.single_apply, if_neg]
    intro h; exact hji (Fin.ext (by omega))
  · simp

/-- **`ker π¹ = im δ_n`**: a Laurent sum is a coboundary iff its coefficients at
`x⁻¹, …, x^{n+1}` vanish. -/
theorem ker_h1CoordC (n : ℤ) : LinearMap.ker (h1CoordC R M n) = LinearMap.range (cechD R M n) := by
  ext η
  rw [mem_range_cechD_iff, LinearMap.mem_ker]
  constructor
  · intro h k hk1 hk2
    have hi : (-1 - k).toNat < h1rank n := by unfold h1rank; omega
    have := congrFun h ⟨_, hi⟩
    rw [h1CoordC_apply] at this
    rwa [show -1 - (((-1 - k).toNat : ℕ) : ℤ) = k by omega] at this
  · intro h
    funext i
    have := (lt_h1rank_iff n i).1 i.2
    exact h _ this (by omega)

lemma h1CoordC_surjective (n : ℤ) : Function.Surjective (h1CoordC R M n) :=
  fun c => ⟨h1LiftC R M n c, h1CoordC_h1LiftC n c⟩

variable (R M)

/-- **`H¹(ℙ¹_R, O(n) ⊗ M) ≃ M^{(-n-1)₊}`**, `[η] ↦ (η_{-1}, …, η_{n+1})`. -/
def h1Equiv (n : ℤ) : H1 R M n ≃ₗ[R] (Fin (h1rank n) → M) :=
  (Submodule.quotEquivOfEq _ _ (ker_h1CoordC n).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (h1CoordC_surjective n))

variable {R M}

@[simp] lemma h1Equiv_mk (n : ℤ) (η : C1 M) :
    h1Equiv R M n (Submodule.Quotient.mk η) = h1CoordC R M n η := rfl

lemma h1Equiv_symm_apply (n : ℤ) (c : Fin (h1rank n) → M) :
    (h1Equiv R M n).symm c = Submodule.Quotient.mk (h1LiftC R M n c) := by
  rw [LinearEquiv.symm_apply_eq, h1Equiv_mk, h1CoordC_h1LiftC]

/-! ### Explicit bases (`M = R`) -/

variable (R)

/-- The monomial basis of `H⁰(ℙ¹_R, O(n))`. -/
def h0Basis (n : ℤ) : Module.Basis (Fin (h0rank n)) R (H0 R R n) :=
  Module.Basis.ofEquivFun (h0Equiv R R n)

/-- The basis of `H¹(ℙ¹_R, O(n))` given by the classes of `x⁻¹, x⁻², …, x^{n+1}`. -/
def h1Basis (n : ℤ) : Module.Basis (Fin (h1rank n)) R (H1 R R n) :=
  Module.Basis.ofEquivFun (h1Equiv R R n)

variable {R}

lemma sum_single_pi_single {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℤ)
    (i : ι) (m : M) : ∑ j, Finsupp.single (e j) (Pi.single i m j) = Finsupp.single (e i) m := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

lemma sum_single_pi_single_nat {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℕ)
    (i : ι) (m : M) : ∑ j, Finsupp.single (e j) (Pi.single i m j) = Finsupp.single (e i) m := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

/-- **The `H⁰` basis is `x^i e₀ = y^{n-i} e∞`, `0 ≤ i ≤ n`.** -/
theorem h0Basis_apply (n : ℤ) (i : Fin (h0rank n)) :
    (h0Basis R n i : C0 R) = (Finsupp.single (i : ℕ) 1, Finsupp.single (n.toNat - i) 1) := by
  rw [h0Basis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [h0Equiv_symm_apply]
  change h0SectionC R R n (Pi.single i 1) = _
  rw [h0SectionC_apply, sum_single_pi_single_nat (fun j : Fin (h0rank n) => (j : ℕ)),
    sum_single_pi_single_nat (fun j : Fin (h0rank n) => n.toNat - (j : ℕ))]

/-- **The `H¹` basis is the classes of `x^{-1-i}`, `0 ≤ i < -n-1`.** -/
theorem h1Basis_apply (n : ℤ) (i : Fin (h1rank n)) :
    h1Basis R n i = Submodule.Quotient.mk (Finsupp.single (-1 - (i : ℤ)) 1) := by
  rw [h1Basis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [h1Equiv_symm_apply, h1LiftC_apply,
    sum_single_pi_single (fun j : Fin (h1rank n) => -1 - ((j : ℕ) : ℤ))]

/-! ### G1–G3 -/

variable (R M)

/-- `H⁰ = 0` for `n ≤ -1`. -/
theorem H0_eq_bot {n : ℤ} (hn : n ≤ -1) : H0 R M n = ⊥ := by
  have h0 : h0rank n = 0 := by unfold h0rank; omega
  rw [eq_bot_iff]
  intro s hs
  have : h0Equiv R M n ⟨s, hs⟩ = 0 := funext fun i => absurd i.2 (by omega)
  have := congrArg Subtype.val ((h0Equiv R M n).map_eq_zero_iff.1 this)
  simpa using this

/-- `H¹ = 0` (i.e. `δ_n` is surjective) for `n ≥ -1`. -/
theorem H1_subsingleton {n : ℤ} (hn : -1 ≤ n) : Subsingleton (H1 R M n) := by
  have h1 : h1rank n = 0 := by unfold h1rank; omega
  refine ⟨fun a b => (h1Equiv R M n).injective (funext fun i => absurd i.2 (by omega))⟩

theorem range_cechD_eq_top {n : ℤ} (hn : -1 ≤ n) : LinearMap.range (cechD R M n) = ⊤ := by
  have := H1_subsingleton R M hn
  rw [← Submodule.Quotient.subsingleton_iff]
  exact this

/-- **(G1)** For `n ≥ 0`: `H⁰(ℙ¹_R, O(n)⊗M) ≃ M^{n+1}` (coefficients of `1, x, …, x^n`) and
`H¹ = 0`. -/
theorem cech_O_nonneg {n : ℤ} (hn : 0 ≤ n) :
    h0rank n = n.toNat + 1 ∧ Nonempty (H0 R M n ≃ₗ[R] (Fin (n.toNat + 1) → M)) ∧
      Subsingleton (H1 R M n) := by
  have h : h0rank n = n.toNat + 1 := by unfold h0rank; omega
  exact ⟨h, ⟨(h0Equiv R M n).trans (LinearEquiv.funCongrLeft R M (finCongr h.symm))⟩,
    H1_subsingleton R M (by omega)⟩

/-- **(G2)** For `n = -1`: `H⁰ = 0` and `H¹ = 0`. -/
theorem cech_O_neg_one : H0 R M (-1) = ⊥ ∧ Subsingleton (H1 R M (-1)) :=
  ⟨H0_eq_bot R M le_rfl, H1_subsingleton R M le_rfl⟩

/-- **(G3)** For `n ≤ -2`: `H⁰ = 0` and `H¹(ℙ¹_R, O(n)⊗M) ≃ M^{-n-1}` (coefficients of
`x⁻¹, …, x^{n+1}`). -/
theorem cech_O_le_neg_two {n : ℤ} (hn : n ≤ -2) :
    H0 R M n = ⊥ ∧ h1rank n = (-n - 1).toNat ∧
      Nonempty (H1 R M n ≃ₗ[R] (Fin (-n - 1).toNat → M)) :=
  ⟨H0_eq_bot R M (by omega), rfl, ⟨h1Equiv R M n⟩⟩

/-! ### The finite free representative `P_n` -/

/-- Degree-0 term of the finite representative: `P_n⁰ = M^{(n+1)₊}`. -/
abbrev Pn0 (n : ℤ) : Type _ := Fin (h0rank n) → M

/-- Degree-1 term of the finite representative: `P_n¹ = M^{(-n-1)₊}`. -/
abbrev Pn1 (n : ℤ) : Type _ := Fin (h1rank n) → M

/-- The differential of `P_n` is zero. -/
def PnD (n : ℤ) : Pn0 M n →ₗ[R] Pn1 M n := 0

variable {R M}

/-- `ι` is a chain map: `δ_n ∘ ι⁰ = ι¹ ∘ d_P`. -/
theorem cechD_comp_h0SectionC (n : ℤ) :
    cechD R M n ∘ₗ h0SectionC R M n = h1LiftC R M n ∘ₗ PnD R M n := by
  refine LinearMap.ext fun c => ?_
  simp only [LinearMap.comp_apply, PnD, LinearMap.zero_apply, map_zero]
  exact h0SectionC_mem n c

/-- `π` is a chain map: `π¹ ∘ δ_n = d_P ∘ π⁰`. -/
theorem h1CoordC_comp_cechD (n : ℤ) :
    h1CoordC R M n ∘ₗ cechD R M n = PnD R M n ∘ₗ h0CoordC R M n := by
  refine LinearMap.ext fun s => ?_
  simp only [LinearMap.comp_apply, PnD, LinearMap.zero_apply]
  rw [← LinearMap.mem_ker, ker_h1CoordC]
  exact LinearMap.mem_range_self _ _

/-! ### Explicit deformation retraction `Č(O(n)) ≃ P_n` -/

variable (R M)

/-- The contracting homotopy `h : C¹ → C⁰`: `x^k e₀ ↦ (0, y^{n-k} e∞)` if `k ≤ n`,
`x^k e₀ ↦ (-x^k e₀, 0)` if `k > n` and `k ≥ 0`, and `x^k e₀ ↦ 0` in the middle range `n < k < 0`. -/
def homotopyC (n : ℤ) : C1 M →ₗ[R] C0 M :=
  Finsupp.lsum R (fun k : ℤ =>
    if k ≤ n then LinearMap.inr R (ℕ →₀ M) (ℕ →₀ M) ∘ₗ Finsupp.lsingle (n - k).toNat
    else if 0 ≤ k then -(LinearMap.inl R (ℕ →₀ M) (ℕ →₀ M) ∘ₗ Finsupp.lsingle k.toNat) else 0)

variable {R M}

lemma homotopyC_single (n k : ℤ) (m : M) :
    homotopyC R M n (Finsupp.single k m) =
      if k ≤ n then ((0 : ℕ →₀ M), Finsupp.single (n - k).toNat m)
      else if 0 ≤ k then (-Finsupp.single k.toNat m, 0) else 0 := by
  unfold homotopyC
  rw [Finsupp.lsum_single]
  split_ifs <;> simp

lemma h1LiftC_h1CoordC_single (n k : ℤ) (m : M) :
    h1LiftC R M n (h1CoordC R M n (Finsupp.single k m)) =
      if n < k ∧ k < 0 then Finsupp.single k m else 0 := by
  rw [h1LiftC_apply]
  split_ifs with hk
  · have hi : (-1 - k).toNat < h1rank n := by unfold h1rank; omega
    rw [Finset.sum_eq_single ⟨_, hi⟩]
    · simp only [h1CoordC_apply]
      rw [show -1 - (((-1 - k).toNat : ℕ) : ℤ) = k by omega, Finsupp.single_eq_same]
    · intro i _ hne
      rw [h1CoordC_apply, Finsupp.single_apply, if_neg, Finsupp.single_zero]
      intro h; apply hne; ext; simp only; omega
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have := (lt_h1rank_iff n i).1 i.2
    rw [h1CoordC_apply, Finsupp.single_apply, if_neg (by omega), Finsupp.single_zero]

/-- **Homotopy identity on `C¹`:** `ι¹ π¹ + δ_n h = id`. -/
theorem homotopy_C1 (n : ℤ) :
    h1LiftC R M n ∘ₗ h1CoordC R M n + cechD R M n ∘ₗ homotopyC R M n = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro k m
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    h1LiftC_h1CoordC_single, homotopyC_single]
  by_cases h1 : k ≤ n
  · rw [if_neg (by omega), if_pos h1, zero_add, cechD_apply, map_zero, sub_zero, resInf_single]
    congr 1; omega
  · by_cases h2 : 0 ≤ k
    · rw [if_neg (by omega), if_neg h1, if_pos h2, zero_add, cechD_apply, map_zero, map_neg,
        res0_single, zero_sub, neg_neg, Int.toNat_of_nonneg h2]
    · rw [if_pos (by omega), if_neg h1, if_neg h2, map_zero, add_zero]

lemma h0SectionC_h0CoordC_single (n : ℤ) (a : ℕ) (m : M) :
    h0SectionC R M n (h0CoordC R M n (Finsupp.single a m, 0)) =
      if (a : ℤ) ≤ n then (Finsupp.single a m, Finsupp.single (n.toNat - a) m) else 0 := by
  have hc : h0CoordC R M n (Finsupp.single a m, 0) =
      fun i : Fin (h0rank n) => if (i : ℕ) = a then m else 0 := by
    funext i; simp [Finsupp.single_apply, eq_comm]
  rw [hc, h0SectionC_apply]
  split_ifs with ha
  · have hi : a < h0rank n := (lt_h0rank_iff n a).2 ha
    rw [Finset.sum_eq_single ⟨a, hi⟩, Finset.sum_eq_single ⟨a, hi⟩]
    · simp
    all_goals first
      | (intro i _ hne; rw [if_neg (fun h => hne (Fin.ext h)), Finsupp.single_zero])
      | simp
  · have : ∀ i : Fin (h0rank n), (i : ℕ) ≠ a := fun i h =>
      ha (by have := (lt_h0rank_iff n i).1 i.2; rw [h] at this; exact this)
    simp [this]

/-- **Homotopy identity on `C⁰`:** `ι⁰ π⁰ + h δ_n = id`. -/
theorem homotopy_C0 (n : ℤ) :
    h0SectionC R M n ∘ₗ h0CoordC R M n + homotopyC R M n ∘ₗ cechD R M n = LinearMap.id := by
  apply LinearMap.prod_ext
  · apply Finsupp.lhom_ext
    intro a m
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.inl_apply, h0SectionC_h0CoordC_single, cechD_apply, map_zero, zero_sub,
      res0_single, map_neg, homotopyC_single]
    by_cases ha : (a : ℤ) ≤ n
    · rw [if_pos ha, if_pos ha]
      ext j <;> simp [show (n - (a : ℤ)).toNat = n.toNat - a by omega]
    · rw [if_neg ha, if_neg ha, if_pos (by positivity)]
      simp
  · apply Finsupp.lhom_ext
    intro b m
    have hc : h0CoordC R M n ((0 : ℕ →₀ M), Finsupp.single b m) = 0 := by
      funext i; simp
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.inr_apply, hc, map_zero, cechD_apply, resInf_single, sub_zero, homotopyC_single,
      zero_add]
    rw [if_pos (by omega), show (n - (n - (b : ℤ))).toNat = b by omega]

/-- **`Č(O(n) ⊗ M)` deformation-retracts onto the finite free representative `P_n`.**  With
`ι = (ι⁰, ι¹)`, `π = (π⁰, π¹)` and `h = homotopyC`: `ι`, `π` are chain maps, `π ∘ ι = id`, and
`ι ∘ π ≃ id` via `h`. -/
theorem cech_deformation_retract (n : ℤ) :
    cechD R M n ∘ₗ h0SectionC R M n = h1LiftC R M n ∘ₗ PnD R M n ∧
    h1CoordC R M n ∘ₗ cechD R M n = PnD R M n ∘ₗ h0CoordC R M n ∧
    h0CoordC R M n ∘ₗ h0SectionC R M n = LinearMap.id ∧
    h1CoordC R M n ∘ₗ h1LiftC R M n = LinearMap.id ∧
    h0SectionC R M n ∘ₗ h0CoordC R M n + homotopyC R M n ∘ₗ cechD R M n = LinearMap.id ∧
    h1LiftC R M n ∘ₗ h1CoordC R M n + cechD R M n ∘ₗ homotopyC R M n = LinearMap.id :=
  ⟨cechD_comp_h0SectionC n, h1CoordC_comp_cechD n,
    LinearMap.ext (h0CoordC_h0SectionC n), LinearMap.ext (h1CoordC_h1LiftC n),
    homotopy_C0 n, homotopy_C1 n⟩

end ArithCoh.P1Cech
