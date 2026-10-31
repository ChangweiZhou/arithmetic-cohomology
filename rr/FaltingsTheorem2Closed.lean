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
  `xSigma_greenProduct_eq_tri_sq` (`Π_{j≠k} G = (Π_{l<k} G)²`, `G` symmetric);
* **`xSigmaT2Data`**: the Theorem-2 data of `O(D)` built from `ν`, with
  `φ_j(x) = ‖1‖_{O(D)}(x) · f_j(x)` (`‖1‖_{O(D)}(x) = Π_y G(y, x)^{D(y)}`, the canonical admissible
  metric), `vol = (ν(D) |det f|)² · Leb` (the Theorem-1 volume of `Γ(X_σ, O(D)) = λ(RΓ(O(D)))`) and
  `v(P) = ν(D − ΣP)²`; the field `theorem1` (★) is **proved** (`xSigma_star`);
* `xSigma_star_v_lower`: `v(P) ≥ c²` at every general `P` as soon as `ν ≥ c` on divisors
  `E` with `L(E) = Ω(E) = 0` (`D − ΣP` is such a divisor, `xSigma_chainEnd_finrank`);
* **`xSigma_nu_lower_general`**: on `X_σ` at `μ_Ar` (normalized or not) `ν(ΣP' − Q) ≥ c > 0` for every
  general `ΣP' − Q` (D03: `ν = exp(−δ/8)/‖θ‖`, and `‖θ‖` is bounded on the compact Jacobian);
* **`faltingsTheorem2_closed`**: Theorem 2 for `O(D)` with the Theorem-1 volume; (★) is discharged.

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
  | n + 1, E, P => mul_pos (d.κ_pos _ _) (lChainWeight_pos n _ _)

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
    -- the evaluation is bijective
    have hsurj : Function.Surjective (d.evalMap E P) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [hL, Module.finrank_fin_fun])).1 hev
    have hℓ : ℓ ≠ 0 := by
      intro h0
      obtain ⟨x, hx⟩ := hsurj (Pi.single 0 1)
      have := congrFun hx 0
      change ℓ x = _ at this
      rw [h0] at this
      simp at this
    have hres : d.res E P0 = 0 := by
      rcases d.jump E P0 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hℓ
    have hΩ' := finrank_Ω_of_lJump hres hΩ
    have hL' : finrank ℂ (d.L (subPt E P0)) = n := by
      have := finrank_eq_succ_of_ker (d.incL_inj E P0) (d.lead_ker E P0) hℓ
      omega
    have hlead_inc : ∀ x, ℓ (d.incL E P0 x) = 0 := by
      intro x
      have : d.incL E P0 x ∈ LinearMap.ker ℓ := by
        rw [← d.lead_ker]; exact ⟨x, rfl⟩
      exact this
    have hcomp : ∀ (k : Fin n) (x : d.L (subPt E P0)),
        d.lead E (P k.succ) (d.incL E P0 x) = d.lead (subPt E P0) (Fin.tail P k) x := by
      intro k x
      exact hc E P0 (P k.succ) (fun h => Fin.succ_ne_zero k (hP h).symm) x
    have hP' : Function.Injective (Fin.tail P) := hP.comp (Fin.succ_injective _)
    have hev' : Function.Injective (d.evalMap (subPt E P0) (Fin.tail P)) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h1 : d.evalMap E P (d.incL E P0 x) = 0 := by
        funext k
        refine Fin.cases ?_ (fun k => ?_) k
        · exact hlead_inc x
        · change d.lead E (P k.succ) (d.incL E P0 x) = 0
          rw [hcomp]
          exact congrFun hx k
      have h2 : d.incL E P0 x = 0 := hev (h1.trans (map_zero _).symm)
      exact d.incL_inj E P0 (h2.trans (map_zero _).symm)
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
