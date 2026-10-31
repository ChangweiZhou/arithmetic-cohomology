import FaltingsTheorem2
import FaltingsLambdaTheorem1

/-! # Theorem 2 from Theorem 1 on `X_σ`: the change-of-volume identity (★)

Faltings, *Calculus on arithmetic surfaces*, pp. 398–399. Theorem 2 (`rr/FaltingsTheorem2.lean`)
takes the data `FaltingsT2VolumeData`: an `L²`-orthonormal basis of `Γ(X, L)` in a unitary frame,
the Theorem-1 volume `vol` on `Γ(X, L)`, a number `v(P)` and Theorem 1's identity

  `vol = (‖det f_j(P_k)‖² · v(P) / Π_{j≠k} G(P_j, P_k)) · Leb`        (★)

at every general `P`. Here (★) is **derived from the Theorem-1 metric system** `ν` on `X_σ`
(`rr/FaltingsLambdaXSigmaGreen.lean`), for `L = O(D)` with `Ω(D) = H¹(O(D)) = 0`:

* abstract (any insertion data): **`InsertionData.IsSystem.lChain`**, the metric along a chain of
  `L`-jumps: for `u : Fin n → L(E)`, `dim L(E) = n`, `Ω(E) = 0` and the evaluation
  `L(E) → ℂⁿ`, `x ↦ (lead_{P_k} x)_k` injective,
  `ν(E) |det u| = ν(E − ΣP) · |det(lead_{P_k} u_j)| · Π_k κ(E − Σ_{l<k} P_l, P_k)`
  (insertion (iii) at every step, plus "the coefficient at `P'` does not see the removal of
  `P ≠ P'`", `LeadCompat`);
* on `X_σ`: `xSigmaLead_eq_eval` (off `supp D` the leading coefficient is the value),
  **`xSigma_lChainWeight_eq`** (`Π_k κ(E_k, P_k) = Π_k ‖1‖_{O(D)}(P_k) / Π_{l<k} G(P_l, P_k)`),
  `greenProduct_eq_triGreen_sq` (`Π_{j≠k} G = (Π_{l<k} G)²`, `G` symmetric), `xSigma_general_facts`;
* **`xSigmaT2Data`**: the Theorem-2 data of `O(D)` built from `ν`, with
  `φ_j(x) = ‖1‖_{O(D)}(x) · f_j(x)` (`‖1‖_{O(D)}(x) = Π_y G(y, x)^{D(y)}`, the canonical admissible
  metric), `vol = (ν(D) |det f|)² · Leb` (the Theorem-1 volume of `Γ(X_σ, O(D)) = λ(RΓ(O(D)))`) and
  `v(P) = ν(D − ΣP)²`; the field `theorem1` (★) is **proved** (`xSigma_star_real`);
* `xSigma_star_v_lower`: `v(P) ≥ c²` at every general `P` as soon as `ν ≥ c` on divisors
  `E` with `L(E) = Ω(E) = 0` (`D − ΣP` is such a divisor, `InsertionData.lChainEnd_finrank`);
* **`xSigma_nu_lower_general`**: on `X_σ` at `μ_Ar` (normalized or not) `ν(ΣP' − Q) ≥ c > 0` for every
  general `ΣP' − Q` (D03: `ν = exp(−δ/8)/‖θ‖`, and `‖θ‖` is bounded on the compact Jacobian,
  `xSigma_thetaNormPic_bdd`);
* **`faltingsTheorem2_closed`**, `faltingsTheorem2_closed_deg` (`d = deg D`, `r ≤ d` by Riemann–Roch):
  Theorem 2 for `O(D)` with the Theorem-1 volume; (★) is discharged.

**What remains of the hypotheses of Theorem 2.** The lower bound `c ≤ v(P)` needs `ν(E) ≥ c` for
**all** `E` of degree `g − 1` with `L(E) = 0` (`E = D − ΣP`, `P` general for `O(D)`). D03 gives
`ν(E) = exp(−δ/8)/‖θ‖(E)` only for `E = ΣP' − Q` in general position. Passing to all such `E` is
T1-i in degree `g − 1` for arbitrary divisors (`ν` depends only on the class, through a `ShiftIso`
built from a meromorphic `f`, roadmap T1-ii (a)) together with Abel/Jacobi inversion (every `E` with
`h⁰(E) = 0` is linearly equivalent to a general `ΣP' − Q`). This enters as the hypothesis
`hlow` of `faltingsTheorem2_closed`. The `L²` facts on the basis (`MemLp`, orthonormality) are the
definition of "orthonormal basis" and enter as hypotheses on `b`.
-/

noncomputable section
set_option autoImplicit false

open Module

namespace ArithCoh.Theta.LambdaLine.InsertionData

variable {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  (d : InsertionData X AL AΩ)

/-! ### Chains of `L`-jumps -/

/-- The end `E − P₀ − … − P_{n−1}` of the chain of insertions at `P₀, …, P_{n−1}`. -/
def lChainEnd : (n : ℕ) → (X →₀ ℤ) → (Fin n → X) → (X →₀ ℤ)
  | 0, E, _ => E
  | n + 1, E, P => lChainEnd n (subPt E (P 0)) (Fin.tail P)

/-- `Π_k κ(E − Σ_{l<k} P_l, P_k)`. -/
def lChainWeight : (n : ℕ) → (X →₀ ℤ) → (Fin n → X) → ℝ
  | 0, _, _ => 1
  | n + 1, E, P => d.κ E (P 0) * lChainWeight n (subPt E (P 0)) (Fin.tail P)

/-- The evaluation `L(E) → ℂⁿ`, `x ↦ (lead_{P_k} x)_k`. -/
def evalMap {n : ℕ} (E : X →₀ ℤ) (P : Fin n → X) : d.L E →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.pi fun k => d.lead E (P k)

/-- The matrix `(lead_{P_k} u_j)_{j,k}`. -/
def evalMat {n : ℕ} (E : X →₀ ℤ) (P : Fin n → X) (u : Fin n → d.L E) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => d.lead E (P k) (u j)

/-- The coefficient at `P'` does not see the removal of `P ≠ P'`. -/
def LeadCompat : Prop :=
  ∀ (D : X →₀ ℤ) (P P' : X), P ≠ P' → ∀ x : d.L (subPt D P),
    d.lead D P' (d.incL D P x) = d.lead (subPt D P) P' x

theorem lChainEnd_eq : ∀ (n : ℕ) (E : X →₀ ℤ) (P : Fin n → X),
    lChainEnd n E P = E - ∑ k, Finsupp.single (P k) 1
  | 0, _, _ => by simp [lChainEnd]
  | n + 1, E, P => by
    rw [lChainEnd, lChainEnd_eq n, Fin.sum_univ_succ]
    simp only [subPt, Fin.tail]
    abel

theorem lChainWeight_pos : ∀ (n : ℕ) (E : X →₀ ℤ) (P : Fin n → X), 0 < d.lChainWeight n E P
  | 0, _, _ => one_pos
  | n + 1, _, _ => mul_pos (d.κ_pos _ _) (lChainWeight_pos n _ _)

/-- The alternating map `u ↦ det (lead_{P_k} u_j)`. -/
def evalAlt {n : ℕ} (E : X →₀ ℤ) (P : Fin n → X) : d.L E [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (Matrix.detRowAlternating).compLinearMap (d.evalMap E P)

theorem evalAlt_apply {n : ℕ} (E : X →₀ ℤ) (P : Fin n → X) (u : Fin n → d.L E) :
    d.evalAlt E P u = (d.evalMat E P u).det := rfl

variable {d}

theorem finrank_Ω_of_lJump {E : X →₀ ℤ} {P : X} (hres : d.res E P = 0)
    (hΩ : finrank ℂ (d.Ω E) = 0) : finrank ℂ (d.Ω (subPt E P)) = 0 := by
  have hb := d.incΩ_bijective_of_lJump hres
  have := LinearMap.finrank_range_of_inj (d.incΩ_inj E P)
  rw [LinearMap.range_eq_top.2 hb.2, finrank_top, hΩ] at this
  exact this

theorem volAbs_pos_of_basis' {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {m : ℕ} (hm : m = finrank ℂ V) (B : Basis (Fin m) ℂ V) : 0 < volAbs ⇑B := by
  subst hm; exact volAbs_basis_pos B

theorem lead_incL_self {E : X →₀ ℤ} {P : X} (x : d.L (subPt E P)) :
    d.lead E P (d.incL E P x) = 0 := by
  have : d.incL E P x ∈ LinearMap.ker (d.lead E P) := by
    rw [← d.lead_ker]; exact ⟨x, rfl⟩
  exact this

/-- One step of a chain of `L`-jumps: the insertion at `P₀` is an `L`-jump, `Ω` stays `0`, `dim L`
drops by one and the evaluation at the remaining points stays injective. -/
theorem lChain_step (hc : d.LeadCompat) {n : ℕ} {E : X →₀ ℤ} {P : Fin (n + 1) → X}
    (hP : Function.Injective P) (hL : finrank ℂ (d.L E) = n + 1) (hΩ : finrank ℂ (d.Ω E) = 0)
    (hev : Function.Injective (d.evalMap E P)) :
    d.lead E (P 0) ≠ 0 ∧ finrank ℂ (d.Ω (subPt E (P 0))) = 0 ∧
      finrank ℂ (d.L (subPt E (P 0))) = n ∧ Function.Injective (Fin.tail P) ∧
      Function.Injective (d.evalMap (subPt E (P 0)) (Fin.tail P)) := by
  have hsurj : Function.Surjective (d.evalMap E P) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hL, Module.finrank_fin_fun])).1 hev
  have hℓ : d.lead E (P 0) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := hsurj (Pi.single 0 1)
    have := congrFun hx 0
    change d.lead E (P 0) x = _ at this
    rw [h0] at this
    simp at this
  have hres : d.res E (P 0) = 0 := by
    rcases d.jump E (P 0) with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h hℓ
  refine ⟨hℓ, finrank_Ω_of_lJump hres hΩ, ?_, hP.comp (Fin.succ_injective _), ?_⟩
  · have := finrank_eq_succ_of_ker (d.incL_inj E (P 0)) (d.lead_ker E (P 0)) hℓ
    omega
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : d.evalMap E P (d.incL E (P 0) x) = 0 := by
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · exact lead_incL_self x
      · change d.lead E (P k.succ) (d.incL E (P 0) x) = 0
        rw [hc E (P 0) (P k.succ) (fun h => Fin.succ_ne_zero k (hP h).symm) x]
        exact congrFun hx k
    have h2 : d.incL E (P 0) x = 0 := hev (h1.trans (map_zero _).symm)
    exact d.incL_inj E (P 0) (h2.trans (map_zero _).symm)

/-- At the end of a chain of `L`-jumps there are no sections and no forms. -/
theorem lChainEnd_finrank (hc : d.LeadCompat) :
    ∀ (n : ℕ) (E : X →₀ ℤ) (P : Fin n → X), Function.Injective P →
      finrank ℂ (d.L E) = n → finrank ℂ (d.Ω E) = 0 → Function.Injective (d.evalMap E P) →
      finrank ℂ (d.L (lChainEnd n E P)) = 0 ∧ finrank ℂ (d.Ω (lChainEnd n E P)) = 0
  | 0, _, _, _, hL, hΩ, _ => ⟨hL, hΩ⟩
  | n + 1, E, P, hP, hL, hΩ, hev => by
    obtain ⟨-, hΩ', hL', hP', hev'⟩ := lChain_step hc hP hL hΩ hev
    exact lChainEnd_finrank hc n _ _ hP' hL' hΩ' hev'

/-- Two functions that are multiples of one function `t` and agree where `t ≠ 0` agree. -/
theorem eq_of_mul_eq {α : Type*} {F₁ F₂ : α → ℝ} {t : α → ℝ} {K₁ K₂ : ℝ}
    (h₁ : ∀ u, F₁ u = K₁ * t u) (h₂ : ∀ u, F₂ u = K₂ * t u) {u₀ : α} (h0 : t u₀ ≠ 0)
    (he : F₁ u₀ = F₂ u₀) : ∀ u, F₁ u = F₂ u := by
  have hK : K₁ = K₂ := by
    rw [h₁, h₂] at he
    exact mul_right_cancel₀ h0 he
  intro u
  rw [h₁, h₂, hK]

/-- **The metric along a chain of `L`-jumps** (Faltings p.398, "`Γ(X, L) ≅ ⊕_j L[P_j]`"): if
`dim L(E) = n`, `Ω(E) = 0` and the evaluation at `P₀, …, P_{n−1}` (distinct) is injective, then for
every `u : Fin n → L(E)`

  `ν(E) |det u| = ν(E − ΣP) · |det(lead_{P_k} u_j)| · Π_k κ(E − Σ_{l<k} P_l, P_k)`. -/
theorem IsSystem.lChain {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (hc : d.LeadCompat) :
    ∀ (n : ℕ) (E : X →₀ ℤ) (P : Fin n → X), Function.Injective P →
      finrank ℂ (d.L E) = n → finrank ℂ (d.Ω E) = 0 → Function.Injective (d.evalMap E P) →
      ∀ u : Fin n → d.L E,
        ν E * volAbs u = ν (lChainEnd n E P) * ‖(d.evalMat E P u).det‖ * d.lChainWeight n E P := by
  intro n
  induction n with
  | zero =>
    intro E P _ hL _ _ u
    rw [volAbs_zero hL, Matrix.det_isEmpty, norm_one]
    simp [lChainEnd, lChainWeight]
  | succ n ih =>
    intro E P hP hL hΩ hev u
    set P0 := P 0
    set ℓ := d.lead E P0
    obtain ⟨hℓ, hΩ', hL', hP', hev'⟩ := lChain_step hc hP hL hΩ hev
    have hlead_inc : ∀ x, ℓ (d.incL E P0 x) = 0 := fun x => lead_incL_self x
    have hcomp : ∀ (k : Fin n) (x : d.L (subPt E P0)),
        d.lead E (P k.succ) (d.incL E P0 x) = d.lead (subPt E P0) (Fin.tail P k) x := by
      intro k x
      exact hc E P0 (P k.succ) (fun h => Fin.succ_ne_zero k (hP h).symm) x
    have IH := ih (subPt E P0) (Fin.tail P) hP' hL' hΩ' hev'
    -- the identity on families `(f, incL ∘ v')`
    have hcons : ∀ (f : d.L E) (v' : Fin n → d.L (subPt E P0)),
        ν E * volAbs (Fin.cons f (d.incL E P0 ∘ v') : Fin (n + 1) → d.L E) =
          ν (subPt E P0) * volAbs v' * d.κ E P0 * ‖ℓ f‖ := by
      intro f v'
      have h := (hν.iso E P0).1 hℓ n 0 v' f Fin.elim0
      rw [volAbs_zero hΩ, volAbs_zero hΩ', mul_one, mul_one] at h
      exact h
    have hdet : ∀ (f : d.L E) (v' : Fin n → d.L (subPt E P0)),
        (d.evalMat E P (Fin.cons f (d.incL E P0 ∘ v'))).det =
          ℓ f * (d.evalMat (subPt E P0) (Fin.tail P) v').det := by
      intro f v'
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      have hz : ∀ i : Fin n, d.evalMat E P (Fin.cons f (d.incL E P0 ∘ v')) i.succ 0 = 0 := by
        intro i
        change d.lead E P0 ((Fin.cons f (d.incL E P0 ∘ v') : Fin (n + 1) → d.L E) i.succ) = 0
        rw [Fin.cons_succ]
        exact hlead_inc _
      simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
        one_mul, Fin.succAbove_zero]
      congr 1
      congr 1
      ext j k
      change d.lead E (P k.succ) ((Fin.cons f (d.incL E P0 ∘ v') : Fin (n + 1) → d.L E) j.succ) =
        d.lead (subPt E P0) (Fin.tail P k) (v' j)
      rw [Fin.cons_succ]
      exact hcomp k (v' j)
    have hgood : ∀ (f : d.L E) (v' : Fin n → d.L (subPt E P0)),
        ν E * volAbs (Fin.cons f (d.incL E P0 ∘ v') : Fin (n + 1) → d.L E) =
          ν (lChainEnd (n + 1) E P) *
            ‖(d.evalMat E P (Fin.cons f (d.incL E P0 ∘ v'))).det‖ *
              d.lChainWeight (n + 1) E P := by
      intro f v'
      rw [hcons, hdet, norm_mul]
      have e1 : lChainEnd (n + 1) E P = lChainEnd n (subPt E P0) (Fin.tail P) := rfl
      have e2 : d.lChainWeight (n + 1) E P =
          d.κ E P0 * d.lChainWeight n (subPt E P0) (Fin.tail P) := rfl
      rw [e1, e2]
      have := IH v'
      calc ν (subPt E P0) * volAbs v' * d.κ E P0 * ‖ℓ f‖
          = (ν (subPt E P0) * volAbs v') * d.κ E P0 * ‖ℓ f‖ := rfl
        _ = _ := by rw [this]; ring
    -- both sides are multiples of `|B.det u|`
    let B : Basis (Fin (n + 1)) ℂ (d.L E) := (finBasis ℂ (d.L E)).reindex (finCongr hL)
    obtain ⟨f₀, hf₀⟩ := exists_eq_one hℓ
    let B' : Basis (Fin n) ℂ (d.L (subPt E P0)) :=
      (finBasis ℂ (d.L (subPt E P0))).reindex (finCongr hL')
    set u₀ : Fin (n + 1) → d.L E := Fin.cons f₀ (d.incL E P0 ∘ ⇑B')
    have hu₀ : B.det u₀ ≠ 0 := by
      intro h0
      have h1 := hcons f₀ ⇑B'
      rw [volAbs_basis' hL.symm B u₀, h0, norm_zero, mul_zero, mul_zero, hf₀, norm_one,
        mul_one] at h1
      have := mul_pos (mul_pos (hν.pos (subPt E P0)) (volAbs_pos_of_basis' hL'.symm B'))
        (d.κ_pos E P0)
      linarith
    refine eq_of_mul_eq (F₁ := fun u => ν E * volAbs u)
      (F₂ := fun u => ν (lChainEnd (n + 1) E P) * ‖(d.evalMat E P u).det‖ *
        d.lChainWeight (n + 1) E P) (t := fun u => ‖B.det u‖) (K₁ := ν E * volAbs ⇑B)
      (K₂ := ν (lChainEnd (n + 1) E P) * ‖d.evalAlt E P ⇑B‖ * d.lChainWeight (n + 1) E P)
      (fun u => by simp only; rw [volAbs_basis' hL.symm B u]; ring) (fun u => ?_)
      (norm_ne_zero_iff.2 hu₀) (hgood f₀ ⇑B') u
    have h := congrArg (fun F => F u) ((d.evalAlt E P).eq_smul_basis_det B)
    simp only [AlternatingMap.smul_apply, smul_eq_mul] at h
    simp only
    rw [← evalAlt_apply, h, norm_mul]
    ring

end ArithCoh.Theta.LambdaLine.InsertionData

/-! ### On `X_σ`: values, admissible weights, the chain weight -/

namespace ArithCoh.Theta.LambdaLine

open AlgebraicGeometry NumberField Filter Set
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

theorem germCoeff_zero_of_continuousAt {z : ℂ} {F : ℂ → ℂ} (hF : ContinuousAt F z) :
    germCoeff 0 z F = F z := by
  unfold germCoeff
  simp only [neg_zero, zpow_zero, one_mul]
  exact (hF.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq

/-- The triangular product `Π_{l<k} G(P_l, P_k)`. -/
def triGreen {X : Type*} (G : X → X → ℝ) {n : ℕ} (P : Fin n → X) : ℝ :=
  ∏ k, ∏ l, if l < k then G (P l) (P k) else 1

theorem triGreen_succ {X : Type*} (G : X → X → ℝ) {n : ℕ} (P : Fin (n + 1) → X) :
    triGreen G P = (∏ k : Fin n, G (P 0) (P k.succ)) * triGreen G (Fin.tail P) := by
  unfold triGreen
  rw [Fin.prod_univ_succ]
  simp only [Fin.not_lt_zero, if_false, Finset.prod_const_one, one_mul]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff, Fin.tail]

theorem triGreen_pos {X : Type*} {G : X → X → ℝ} (hG : ∀ p q, q ≠ p → 0 < G p q) {n : ℕ}
    {P : Fin n → X} (hP : Function.Injective P) : 0 < triGreen G P := by
  unfold triGreen
  refine Finset.prod_pos fun k _ => Finset.prod_pos fun l _ => ?_
  split_ifs with h
  · exact hG _ _ fun e => (ne_of_lt h) (hP e).symm
  · exact one_pos

/-- `Π_{j≠k} G(P_j, P_k) = (Π_{l<k} G(P_l, P_k))²` for a symmetric `G`. -/
theorem greenProduct_eq_triGreen_sq {X : Type*} {G : X → X → ℝ} (hGs : ∀ p q, G p q = G q p)
    {n : ℕ} (P : Fin n → X) :
    (∏ j, ∏ k ∈ Finset.univ.erase j, G (P j) (P k)) = triGreen G P ^ 2 := by
  have h1 : ∀ j, (∏ k ∈ Finset.univ.erase j, G (P j) (P k)) =
      (∏ k, if j < k then G (P j) (P k) else 1) * ∏ k, if k < j then G (P j) (P k) else 1 := by
    intro j
    rw [← Finset.filter_ne', Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rcases lt_trichotomy j k with h | h | h
    · rw [if_pos (ne_of_gt h), if_pos h, if_neg (not_lt.2 h.le), mul_one]
    · subst h; simp
    · rw [if_pos (ne_of_lt h), if_neg (not_lt.2 h.le), if_pos h, one_mul]
  rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib, sq]
  congr 1
  · unfold triGreen
    rw [Finset.prod_comm]
  · unfold triGreen
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp [hGs]

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsT2ClosedTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (hSmooth) in
/-- The value of a chart family `f` at `x`, read in MDol's chart at `x`. -/
def xSigmaEval (f : I → ℂ → ℂ) (x : ComplexRationalPoint C σ) : ℂ :=
  f (complexFibreRRChartAt (hSmooth := hSmooth) x) (complexFibreRRCentreAt (hSmooth := hSmooth) x)

/-- **Off `supp D` the leading coefficient is the value.** -/
theorem xSigmaLead_eq_eval (D : ComplexFibreAnalyticDivisor C σ) (x : ComplexRationalPoint C σ)
    (hx : D x = 0) (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaLead D x f = xSigmaEval hSmooth f.val x := by
  rw [xSigmaLead_eq_germ, hx, neg_zero]
  apply germCoeff_zero_of_continuousAt
  have hz := xSigma_centre_mem (hSmooth := hSmooth) x
  obtain ⟨h1, -, -, -⟩ := f.2
  refine (h1 _ _ hz ?_).continuousAt
  rw [xSigma_centre_symm]; exact hx

/-- On `supp D` the values are normalized to `0`. -/
theorem xSigmaEval_eq_zero (D : ComplexFibreAnalyticDivisor C σ) (x : ComplexRationalPoint C σ)
    (hx : D x ≠ 0) (f : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaEval hSmooth f.val x = 0 := by
  have hz := xSigma_centre_mem (hSmooth := hSmooth) x
  obtain ⟨-, h2, -, -⟩ := f.2
  exact (h2 _ _ hz (by rw [xSigma_centre_symm]; exact hx)).1

/-- **The canonical admissible metric of `O(D)`**: `‖1‖_{O(D)}(x) = Π_y G(y, x)^{D(y)}`. -/
def xSigmaAdmWeight (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    (D : ComplexFibreAnalyticDivisor C σ) (x : ComplexRationalPoint C σ) : ℝ :=
  ∏ y ∈ D.support, G y x ^ (D y)

theorem xSigmaAdmWeight_eq_of_subset (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
    {D : ComplexFibreAnalyticDivisor C σ} {T : Finset (ComplexRationalPoint C σ)}
    (hT : D.support ⊆ T) (x : ComplexRationalPoint C σ) :
    xSigmaAdmWeight G D x = ∏ y ∈ T, G y x ^ (D y) := by
  unfold xSigmaAdmWeight
  refine Finset.prod_subset hT fun y _ hy => ?_
  rw [Finsupp.notMem_support_iff.1 hy, zpow_zero]

theorem xSigmaAdmWeight_pos {G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ}
    (hG : ∀ p q, q ≠ p → 0 < G p q) {D : ComplexFibreAnalyticDivisor C σ}
    {x : ComplexRationalPoint C σ} (hx : D x = 0) : 0 < xSigmaAdmWeight G D x := by
  unfold xSigmaAdmWeight
  refine Finset.prod_pos fun y hy => zpow_pos (hG y x fun e => ?_) _
  subst e
  exact Finsupp.mem_support_iff.1 hy hx

/-- `Π_{y∈T} G(y, x)^{(D − p)(y)} = Π_{y∈T} G(y, x)^{D(y)} · G(p, x)⁻¹` for `x ≠ p ∈ T`. -/
theorem prod_zpow_subPt {G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ}
    (hG : ∀ p q, q ≠ p → 0 < G p q) (D : ComplexFibreAnalyticDivisor C σ)
    {T : Finset (ComplexRationalPoint C σ)} {p x : ComplexRationalPoint C σ} (hp : p ∈ T)
    (hx : x ≠ p) :
    ∏ y ∈ T, G y x ^ ((subPt D p) y) = (∏ y ∈ T, G y x ^ (D y)) * (G p x)⁻¹ := by
  classical
  have h : ∀ y ∈ T, G y x ^ ((subPt D p) y) =
      G y x ^ (D y) * (if y = p then (G p x)⁻¹ else 1) := by
    intro y _
    by_cases hy : y = p
    · subst hy
      rw [subPt_apply_self, if_pos rfl, zpow_sub₀ (hG y x hx).ne', zpow_one, div_eq_mul_inv]
    · rw [subPt_apply_ne D hy, if_neg hy, mul_one]
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_ite_eq' T p, if_pos hp]

variable (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

variable [ConnectedSpace (ComplexRationalPoint C σ)]

local notation "dX" => xSigmaInsertionData C σ hSmooth G hG hR

theorem xSigma_leadCompat : (dX).LeadCompat :=
  fun _ _ _ h x => xSigma_lL1 G hG hR h x

/-- **The chain weight on `X_σ`**: for distinct `P_k ∉ supp D`,
`Π_k κ(D − Σ_{l<k} P_l, P_k) = Π_k ‖1‖_{O(D)}(P_k) / Π_{l<k} G(P_l, P_k)`. -/
theorem xSigma_lChainWeight_eq (T : Finset (ComplexRationalPoint C σ)) :
    ∀ (n : ℕ) (D : ComplexFibreAnalyticDivisor C σ) (P : Fin n → ComplexRationalPoint C σ),
      D.support ⊆ T → (∀ k, P k ∈ T) → Function.Injective P → (∀ k, D (P k) = 0) →
      (dX).lChainWeight n D P = (∏ k, ∏ y ∈ T, G y (P k) ^ (D y)) / triGreen G P
  | 0, _, _, _, _, _, _ => by simp [InsertionData.lChainWeight, triGreen]
  | n + 1, D, P, hT, hPT, hP, hD => by
    classical
    have hT' : (subPt D (P 0)).support ⊆ T := by
      intro y hy
      by_cases h : y = P 0
      · rw [h]; exact hPT 0
      · rw [Finsupp.mem_support_iff, subPt_apply_ne D h] at hy
        exact hT (Finsupp.mem_support_iff.2 hy)
    have hne : ∀ k : Fin n, P k.succ ≠ P 0 := fun k h => Fin.succ_ne_zero k (hP h)
    have hD' : ∀ k : Fin n, (subPt D (P 0)) (Fin.tail P k) = 0 := fun k => by
      rw [Fin.tail, subPt_apply_ne D (hne k)]; exact hD _
    have ih := xSigma_lChainWeight_eq T n (subPt D (P 0)) (Fin.tail P) hT'
      (fun k => hPT _) (hP.comp (Fin.succ_injective _)) hD'
    have hκ : (dX).κ D (P 0) = ∏ y ∈ T, G y (P 0) ^ (D y) := by
      change xSigmaFibreWeight (hSmooth := hSmooth) G D (P 0) = _
      rw [xSigmaFibreWeight_eq_of_subset G hT, hD 0, neg_zero, zpow_zero, one_mul]
      exact Finset.prod_erase _ (by rw [hD 0, zpow_zero])
    change (dX).κ D (P 0) * (dX).lChainWeight n (subPt D (P 0)) (Fin.tail P) = _
    rw [ih, hκ, triGreen_succ, Fin.prod_univ_succ]
    simp only [Fin.tail]
    rw [Finset.prod_congr rfl fun k _ => prod_zpow_subPt hG D (hPT 0) (hne k),
      Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    ring

end ArithCoh.Theta.LambdaLine

/-! ### The Theorem-2 data of `O(D)` from the Theorem-1 system, and Theorem 2 -/

namespace ArithCoh.Faltings.Theorem2

open AlgebraicGeometry NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta.LambdaLine ArithCoh.Faltings.Noether

section Closed

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance faltingsT2ClosedPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance faltingsT2ClosedPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  [ConnectedSpace (ComplexRationalPoint C σ)]

local notation "μA" => complexFibreGlobalAreaMeasure C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "Gr" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "dG" => xSigmaGreenInsertionData C σ hSmooth P A hConnected

local instance faltingsT2ClosedAreaFinite : IsFiniteMeasure μA :=
  complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth _ P A

/-- The unitary-frame value `‖1‖_{O(D)}(x) · f(x)` of `f ∈ L(D) = Γ(X_σ, O(D))` (its absolute value
is the pointwise norm of the section for the canonical admissible metric of `G`). -/
def xSigmaUnitary (D : ComplexFibreAnalyticDivisor C σ)
    (f : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ℂ → ℂ)
    (x : ComplexRationalPoint C σ) : ℂ :=
  (xSigmaAdmWeight (Gr) D x : ℂ) * xSigmaEval hSmooth f x

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
theorem xSigmaGr_pos : ∀ p q : ComplexRationalPoint C σ, q ≠ p → 0 < Gr p q :=
  xSigmaGreen_pos' C σ hSmooth P A hConnected

/-- **The facts at a general point** `Q` (`det φ_j(Q_k) ≠ 0`): `Q_k ∉ supp D`, the `Q_k` are distinct,
the evaluation `L(D) → ℂʳ` is injective, and `det φ_j(Q_k) = Π_k ‖1‖_{O(D)}(Q_k) · det(lead_{Q_k} b_j)`. -/
theorem xSigma_general_facts (D : ComplexFibreAnalyticDivisor C σ) {r : ℕ}
    (b : Basis (Fin r) ℂ ((dG).L D)) (Q : Fin r → ComplexRationalPoint C σ)
    (hQ : (faltingsT2EvalMatrix (fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val)
      Q).det ≠ 0) :
    (∀ k, D (Q k) = 0) ∧ Function.Injective Q ∧ Function.Injective ((dG).evalMap D Q) ∧
      (faltingsT2EvalMatrix (fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) Q).det =
        (∏ k, (xSigmaAdmWeight (Gr) D (Q k) : ℂ)) * ((dG).evalMat D Q ⇑b).det := by
  classical
  have hD : ∀ k, D (Q k) = 0 := by
    by_contra h
    push_neg at h
    obtain ⟨k, hk⟩ := h
    refine hQ (Matrix.det_eq_zero_of_column_eq_zero k fun j => ?_)
    change xSigmaUnitary C σ hSmooth P A hConnected D (b j).val (Q k) = 0
    unfold xSigmaUnitary
    rw [xSigmaEval_eq_zero D (Q k) hk (b j), mul_zero]
  have hM : faltingsT2EvalMatrix (fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) Q =
      Matrix.of fun j k => (xSigmaAdmWeight (Gr) D (Q k) : ℂ) * (dG).evalMat D Q ⇑b j k := by
    ext j k
    change xSigmaUnitary C σ hSmooth P A hConnected D (b j).val (Q k) =
      (xSigmaAdmWeight (Gr) D (Q k) : ℂ) * xSigmaLead D (Q k) (b j)
    unfold xSigmaUnitary
    rw [xSigmaLead_eq_eval D (Q k) (hD k) (b j)]
  have hdet : (faltingsT2EvalMatrix (fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val)
      Q).det = (∏ k, (xSigmaAdmWeight (Gr) D (Q k) : ℂ)) * ((dG).evalMat D Q ⇑b).det := by
    rw [hM, Matrix.det_mul_row]
  have hM0 : ((dG).evalMat D Q ⇑b).det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact hQ hdet
  refine ⟨hD, faltingsT2_injective_of_det_ne_zero _ _ hQ, ?_, hdet⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hv : Matrix.vecMul (b.repr x : Fin r → ℂ) ((dG).evalMat D Q ⇑b) = 0 := by
    funext k
    have h1 := congrFun hx k
    change (dG).lead D (Q k) x = 0 at h1
    rw [← b.sum_repr x, map_sum] at h1
    simp only [map_smul, smul_eq_mul] at h1
    simpa [Matrix.vecMul, dotProduct, InsertionData.evalMat] using h1
  have h0 := Matrix.eq_zero_of_vecMul_eq_zero hM0 hv
  rw [← b.sum_repr x]
  simp [show ∀ i, b.repr x i = 0 from fun i => congrFun h0 i]

/-- **(★) on `X_σ`, real form**: at a general point `Q`,
`(ν(D) |det b|)² = ‖det φ_j(Q_k)‖² · ν(D − ΣQ)² / Π_{j≠k} G(Q_j, Q_k)`. -/
theorem xSigma_star_real (ν : ComplexFibreAnalyticDivisor C σ → ℝ) (hν : (dG).IsSystem ν)
    (D : ComplexFibreAnalyticDivisor C σ) (hΩ : finrank ℂ ((dG).Ω D) = 0) {r : ℕ}
    (b : Basis (Fin r) ℂ ((dG).L D)) (Q : Fin r → ComplexRationalPoint C σ)
    (hQ : (faltingsT2EvalMatrix (fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val)
      Q).det ≠ 0) :
    (ν D * volAbs ⇑b) ^ 2 =
      ‖(faltingsT2EvalMatrix (fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val)
        Q).det‖ ^ 2 * ν (D - ∑ k, Finsupp.single (Q k) 1) ^ 2 / faltingsT2GreenProduct (Gr) Q := by
  classical
  obtain ⟨hD, hinj, hev, hdet⟩ := xSigma_general_facts C σ hSmooth P A hConnected D b Q hQ
  have hG := xSigmaGr_pos C σ hSmooth P A hConnected
  have hR := xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected
  have hr : finrank ℂ ((dG).L D) = r := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hc := hν.lChain (xSigma_leadCompat (hSmooth := hSmooth) (Gr) hG hR) r D Q hinj hr hΩ hev ⇑b
  set T := D.support ∪ Finset.univ.image Q
  have hw : (dG).lChainWeight r D Q = (∏ k, ∏ y ∈ T, Gr y (Q k) ^ (D y)) / triGreen (Gr) Q :=
    xSigma_lChainWeight_eq (hSmooth := hSmooth) (Gr) hG hR T r D Q
    Finset.subset_union_left
    (fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hinj hD
  rw [Finset.prod_congr rfl
    (fun k _ => (xSigmaAdmWeight_eq_of_subset (Gr) Finset.subset_union_left (Q k)).symm)] at hw
  change ν D * volAbs ⇑b = ν (InsertionData.lChainEnd r D Q) * ‖((dG).evalMat D Q ⇑b).det‖ *
    (dG).lChainWeight r D Q at hc
  rw [InsertionData.lChainEnd_eq] at hc
  have hWn : ‖∏ k, (xSigmaAdmWeight (Gr) D (Q k) : ℂ)‖ = ∏ k, xSigmaAdmWeight (Gr) D (Q k) := by
    rw [norm_prod]
    exact Finset.prod_congr rfl fun k _ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (xSigmaAdmWeight_pos hG (hD k)).le]
  have ht := triGreen_pos hG hinj
  rw [hc, hw, hdet, norm_mul, hWn, faltingsT2GreenProduct,
    greenProduct_eq_triGreen_sq (xSigmaGreen_symm C σ hSmooth P A hConnected)]
  field_simp

/-- **The Theorem-2 data of `L = O(D)` from the Theorem-1 metric system `ν`**: `b` an
`L²(μ)`-orthonormal basis of `Γ(X_σ, O(D))` (in the unitary values `xSigmaUnitary`), `vol` the
Theorem-1 volume `(ν(D) |det b|)² · Leb` of `Γ = λ(RΓ(O(D)))` (`H¹ = Ω(D) = 0`), `v(Q) = ν(D − ΣQ)²`;
the field (★) is `xSigma_star_real`. -/
def xSigmaT2Data (ν : ComplexFibreAnalyticDivisor C σ → ℝ) (hν : (dG).IsSystem ν)
    (D : ComplexFibreAnalyticDivisor C σ) (hΩ : finrank ℂ ((dG).Ω D) = 0) {r : ℕ}
    (b : Basis (Fin r) ℂ ((dG).L D))
    (hmem : ∀ j, MemLp (xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) 2 μA)
    (hON : FaltingsT2Orthonormal μA fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) :
    FaltingsT2VolumeData μA (Gr) r where
  φ := fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val
  memLp := hmem
  orthonormal := hON
  vol := ENNReal.ofReal ((ν D * volAbs ⇑b) ^ 2) • volume
  v := fun Q => ν (D - ∑ k, Finsupp.single (Q k) 1) ^ 2
  v_pos := fun _ _ => pow_pos (hν.pos _) 2
  theorem1 := fun Q hQ => congrArg (fun t => ENNReal.ofReal t • volume)
    (xSigma_star_real C σ hSmooth P A hConnected ν hν D hΩ b Q hQ)

/-- `v(Q) = ν(D − ΣQ)² ≥ c²` at every general `Q`, as soon as `ν ≥ c ≥ 0` on divisors without
sections and forms (`D − ΣQ` is one, `lChainEnd_finrank`). -/
theorem xSigma_star_v_lower (ν : ComplexFibreAnalyticDivisor C σ → ℝ) (hν : (dG).IsSystem ν)
    (D : ComplexFibreAnalyticDivisor C σ) (hΩ : finrank ℂ ((dG).Ω D) = 0) {r : ℕ}
    (b : Basis (Fin r) ℂ ((dG).L D))
    (hmem : ∀ j, MemLp (xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) 2 μA)
    (hON : FaltingsT2Orthonormal μA fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val)
    {c : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ E, finrank ℂ ((dG).L E) = 0 → finrank ℂ ((dG).Ω E) = 0 → c ≤ ν E)
    (Q : Fin r → ComplexRationalPoint C σ)
    (hQ : (faltingsT2EvalMatrix (xSigmaT2Data C σ hSmooth P A hConnected ν hν D hΩ b hmem hON).φ
      Q).det ≠ 0) :
    c ^ 2 ≤ (xSigmaT2Data C σ hSmooth P A hConnected ν hν D hΩ b hmem hON).v Q := by
  obtain ⟨-, hinj, hev, -⟩ := xSigma_general_facts C σ hSmooth P A hConnected D b Q hQ
  have hr : finrank ℂ ((dG).L D) = r := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨hL0, hΩ0⟩ := InsertionData.lChainEnd_finrank
    (xSigma_leadCompat (hSmooth := hSmooth) (Gr) (xSigmaGr_pos C σ hSmooth P A hConnected)
      (xSigmaGreen_resNorm_pos C σ hSmooth P A hConnected)) r D Q hinj hr hΩ hev
  rw [InsertionData.lChainEnd_eq] at hL0 hΩ0
  exact pow_le_pow_left₀ hc (hlow _ hL0 hΩ0) 2

/-- **Faltings' Theorem 2 for `O(D)` with the Theorem-1 volume** (p. 398): (★) is derived from the
Theorem-1 system `ν` (`xSigmaT2Data`). For `ε > 0` and `c > 0` there is `d₀` such that for every
`d ≥ d₀`, `0 < r ≤ d`, every Theorem-1 system `ν` with `ν ≥ c` on divisors without sections and
forms, every `D` with `H¹(O(D)) = Ω(D) = 0` and every `L²(μ)`-orthonormal basis `b` of `Γ(X_σ, O(D))`
(`r = h⁰`): `Vol{f : ∫ ‖f‖² dμ ≤ 1} ≥ exp(−ε d²)`. -/
theorem faltingsTheorem2_closed (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ r : ℕ, 0 < r → r ≤ d →
      ∀ (ν : ComplexFibreAnalyticDivisor C σ → ℝ) (hν : (dG).IsSystem ν),
        (∀ E, finrank ℂ ((dG).L E) = 0 → finrank ℂ ((dG).Ω E) = 0 → c ≤ ν E) →
        ∀ (D : ComplexFibreAnalyticDivisor C σ) (hΩ : finrank ℂ ((dG).Ω D) = 0)
          (b : Basis (Fin r) ℂ ((dG).L D))
          (hmem : ∀ j, MemLp (xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) 2 μA)
          (hON : FaltingsT2Orthonormal μA
            fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val),
          Real.exp (-(ε * (d : ℝ) ^ 2)) ≤
            faltingsT2Volume μA (Gr) (xSigmaT2Data C σ hSmooth P A hConnected ν hν D hΩ b hmem hON) := by
  obtain ⟨d₀, h⟩ := faltingsTheorem2 C σ hSmooth P A hConnected ε hε (c ^ 2) (pow_pos hc 2)
  exact ⟨d₀, fun d hd r hr hrd ν hν hlow D hΩ b hmem hON => h d hd r hr hrd _
    (xSigma_star_v_lower C σ hSmooth P A hConnected ν hν D hΩ b hmem hON hc.le hlow)⟩

/-- **Theorem 2 in the degree of `D`** (`d = deg D`, `g ≥ 1`): `r = h⁰(O(D)) = d + 1 − g` by
Riemann–Roch (`Ω(D) = 0`), so `0 < r ≤ d` for `d ≥ max(d₀, g)`. -/
theorem faltingsTheorem2_closed_deg (hg : 0 < complexFibreAnalyticGenus C σ hSmooth)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hc : 0 < c) :
    ∃ d₀ : ℕ, ∀ (D : ComplexFibreAnalyticDivisor C σ),
      (d₀ : ℤ) ≤ complexFibreAnalyticDivisorDeg D →
      ∀ (ν : ComplexFibreAnalyticDivisor C σ → ℝ) (hν : (dG).IsSystem ν),
        (∀ E, finrank ℂ ((dG).L E) = 0 → finrank ℂ ((dG).Ω E) = 0 → c ≤ ν E) →
        ∀ (hΩ : finrank ℂ ((dG).Ω D) = 0) {r : ℕ} (b : Basis (Fin r) ℂ ((dG).L D))
          (hmem : ∀ j, MemLp (xSigmaUnitary C σ hSmooth P A hConnected D (b j).val) 2 μA)
          (hON : FaltingsT2Orthonormal μA
            fun j => xSigmaUnitary C σ hSmooth P A hConnected D (b j).val),
          Real.exp (-(ε * (complexFibreAnalyticDivisorDeg D : ℝ) ^ 2)) ≤
            faltingsT2Volume μA (Gr) (xSigmaT2Data C σ hSmooth P A hConnected ν hν D hΩ b hmem hON) := by
  obtain ⟨d₀, h⟩ := faltingsTheorem2_closed C σ hSmooth P A hConnected ε hε c hc
  refine ⟨max d₀ (complexFibreAnalyticGenus C σ hSmooth), fun D hD ν hν hlow hΩ r b hmem hON => ?_⟩
  have hRR := (complexFibreAnalyticRiemannRoch_all C σ hSmooth D).2.2
  change (finrank ℂ ((dG).L D) : ℤ) - finrank ℂ ((dG).Ω D) = _ at hRR
  have hr : finrank ℂ ((dG).L D) = r := by rw [finrank_eq_card_basis b, Fintype.card_fin]
  rw [hr, hΩ] at hRR
  have hd0 : (0 : ℤ) ≤ complexFibreAnalyticDivisorDeg D := by
    have : (0 : ℤ) ≤ (max d₀ (complexFibreAnalyticGenus C σ hSmooth) : ℕ) := Int.natCast_nonneg _
    omega
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le hd0
  have hmax : (max d₀ (complexFibreAnalyticGenus C σ hSmooth) : ℤ) ≤ d := by rw [← hd]; exact_mod_cast hD
  have h1 : d₀ ≤ d := by omega
  have h2 : complexFibreAnalyticGenus C σ hSmooth ≤ d := by omega
  have hcast : (complexFibreAnalyticDivisorDeg D : ℝ) = (d : ℝ) := by rw [hd]; rfl
  rw [hcast]
  exact h d h1 r (by omega) (by omega) ν hν hlow D hΩ b hmem hON

end Closed

end ArithCoh.Faltings.Theorem2

/-! ### The lower bound of `ν` at general divisors `ΣP − Q` (D03 and compactness of `Jac`) -/

namespace ArithCoh.Faltings.Noether

open AlgebraicGeometry NumberField Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.RelativeCanonical

section MuArLower

local instance faltingsT2ClosedMuArTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsT2ClosedMuArCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsT2ClosedMuArT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)

omit [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)] in
/-- **`‖θ‖` is bounded on `Pic_{g−1}(X_σ)`**: it is continuous on the compact Jacobian. -/
theorem xSigma_thetaNormPic_bdd (p₀ : ComplexRationalPoint C₀ σ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
      (Q : ComplexRationalPoint C₀ σ), (θN p₀) Pt Q ≤ B := by
  haveI := hConnected
  letI : Fact (IsSiegel (xSigmaMarkingD C₀ σ hSmooth P hConnected).periodMatrix) :=
    ⟨(xSigmaMarkingD C₀ σ hSmooth P hConnected).isSiegel⟩
  obtain ⟨B, hB⟩ := (isCompact_range
    (continuous_thetaNormJac (xSigmaMarkingD C₀ σ hSmooth P hConnected).periodMatrix)).bddAbove
  exact ⟨max B 1, lt_max_of_lt_right one_pos, fun Pt Q => le_max_of_le_left (hB ⟨_, rfl⟩)⟩

/-- **`v` is bounded below at general divisors** (Faltings p.399: "as `v` comes from a metric on
`O(−Θ)` it is bounded below by a positive constant"): for every Theorem-1 system `ν` at `G_{μ_Ar}`
there is `c > 0` with `c ≤ ν(ΣP − Q)` for every `ΣP − Q` in general position. (D03:
`ν₀(ΣP − Q) = exp(−δ/8)/‖θ‖(ΣP − Q)` for the normalized system, and `‖θ‖ ≤ B`.) -/
theorem xSigma_nu_lower_general (p₀ : ComplexRationalPoint C₀ σ)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Pt : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ)
      (Q : ComplexRationalPoint C₀ σ),
      FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
        (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q →
      c ≤ ν (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) := by
  obtain ⟨ν₀, hν₀, hn₀⟩ := xSigma_exists_normalized_system C σ hSmooth P hGI hg hConnected
  obtain ⟨c₁, hc₁, hc⟩ := hν₀.unique hν
  obtain ⟨B, hB, hθ⟩ := xSigma_thetaNormPic_bdd C σ hSmooth P hg hConnected p₀
  set e := Real.exp (-(FaltingsDeltaSpec.delta
    (faltingsDeltaSpecXSigma_riemann C σ hSmooth P hGI hg hConnected p₀)) / 8)
  refine ⟨c₁ * (e * B⁻¹), by positivity, fun Pt Q hgen => ?_⟩
  rw [hc, xSigma_D03_riemann C σ hSmooth P hGI hg hConnected p₀ hν₀ hn₀ Pt Q hgen]
  have hpos : 0 < (θN p₀) Pt Q := hgen.1
  have : B⁻¹ ≤ ((θN p₀) Pt Q)⁻¹ := inv_anti₀ hpos (hθ Pt Q)
  have he : 0 < e := Real.exp_pos _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this he.le) hc₁.le

end MuArLower

end ArithCoh.Faltings.Noether
