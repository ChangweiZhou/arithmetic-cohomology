module

public import RequestProject.Theta.Surface.FaltingsLambdaLine

/-!
# Faltings' Theorem 1 (p.395) as a statement about metric systems on insertion data

Faltings defines the metric on `λ(RΓ(X, O(D))) = Λ^{top} L(D) ⊗ Λ^{top} Ω(D)` by starting from a
metric on `λ(RΓ(X, O))` and requiring that every insertion isomorphism

  `λ(RΓ(O(D))) ≅ λ(RΓ(O(D − P))) ⊗ O(D)[P]`                                          (iii)

be an isometry. This file isolates the combinatorial part of that argument.

* `InsertionData X AL AΩ`: for every divisor `D` on the point type `X`, finite-dimensional
  spaces `L D`, `Ω D`, and for every `D`, `P` the maps of the insertion sequence: `incL :
  L(D − P) ↪ L(D)`, `incΩ : Ω(D) ↪ Ω(D − P)`, the leading coefficient `lead : L(D) → ℂ` at `P`
  (kernel `L(D − P)`), the residue-type coefficient `res : Ω(D − P) → ℂ` at `P` (kernel `Ω(D)`),
  exactly one of which is nonzero (Riemann–Roch / the residue theorem: `h⁰` and `h¹` cannot jump
  together, and one of them jumps), and the fibre weight `κ D P > 0` (the norm, in the canonical
  admissible metric of `O(D)`, of the fibre element of leading coefficient `1`).
* `IsoAt d D P a b`: (iii) at `(D, P)` is an isometry for the metric `a` on `λ(D)` and `b` on
  `λ(D − P)` (a metric being `∧v ⊗ ∧w ↦ a · |det v| · |det w|`).
* **`isoAt_iff`**: `IsoAt d D P a b ↔ a = insFactor d D P * b` with `insFactor d D P > 0`
  (from `lJump_iff`, `omegaJump_iff`).
* `IsSystem d ν`: (iii) holds at every `(D, P)`.
* **`IsSystem.unique`** (the uniqueness clause of Theorem 1, "unique up to a common scalar
  factor"): two systems differ by one positive constant. **`IsSystem.eq_of_base`**: a system is
  determined by its value on `λ(O)`.
* **`IsSystem.scale`**, **`IsSystem.of_base`**-type facts: `c · ν` is a system.
* **`isSystem_square`**: every system satisfies the square identity
  `insFactor D P · insFactor (D − P) P' = insFactor D P' · insFactor (D − P') P` (the two orders of
  inserting two points give the same metric: Faltings' "consequence of `G(P, Q) = G(Q, P)`").
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Module

namespace ArithCoh.Theta.LambdaLine

/-- `D − P`. -/
abbrev subPt {X : Type*} (D : X →₀ ℤ) (P : X) : X →₀ ℤ := D - Finsupp.single P 1

/-- **Insertion data** for Theorem 1 (see the module docstring). -/
structure InsertionData (X : Type*) (AL AΩ : Type*) [AddCommGroup AL] [Module ℂ AL]
    [AddCommGroup AΩ] [Module ℂ AΩ] where
  L : (X →₀ ℤ) → Submodule ℂ AL
  Ω : (X →₀ ℤ) → Submodule ℂ AΩ
  finL : ∀ D, FiniteDimensional ℂ (L D)
  finΩ : ∀ D, FiniteDimensional ℂ (Ω D)
  incL : ∀ D P, L (subPt D P) →ₗ[ℂ] L D
  incΩ : ∀ D P, Ω D →ₗ[ℂ] Ω (subPt D P)
  lead : ∀ D (_P : X), L D →ₗ[ℂ] ℂ
  res : ∀ D P, Ω (subPt D P) →ₗ[ℂ] ℂ
  incL_inj : ∀ D P, Function.Injective (incL D P)
  incΩ_inj : ∀ D P, Function.Injective (incΩ D P)
  lead_ker : ∀ D P, LinearMap.range (incL D P) = LinearMap.ker (lead D P)
  res_ker : ∀ D P, LinearMap.range (incΩ D P) = LinearMap.ker (res D P)
  jump : ∀ D P, (lead D P ≠ 0 ∧ res D P = 0) ∨ (lead D P = 0 ∧ res D P ≠ 0)
  κ : (X →₀ ℤ) → X → ℝ
  κ_pos : ∀ D P, 0 < κ D P

namespace InsertionData

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] (d : InsertionData X AL AΩ)

instance instFinL (D : X →₀ ℤ) : FiniteDimensional ℂ (d.L D) := d.finL D
instance instFinΩ (D : X →₀ ℤ) : FiniteDimensional ℂ (d.Ω D) := d.finΩ D

/-- Theorem 1 (iii) at `(D, P)`: the insertion isomorphism is an isometry for the metric `a` on
`λ(D)` and `b` on `λ(D − P)` (in the jump case that occurs). -/
def IsoAt (D : X →₀ ℤ) (P : X) (a b : ℝ) : Prop :=
  (d.lead D P ≠ 0 → ∀ (n m : ℕ) (v' : Fin n → d.L (subPt D P)) (f : d.L D) (w : Fin m → d.Ω D),
    a * volAbs (Fin.cons f (d.incL D P ∘ v') : Fin (n + 1) → d.L D) * volAbs w =
      b * volAbs v' * volAbs (d.incΩ D P ∘ w) * d.κ D P * ‖d.lead D P f‖) ∧
  (d.res D P ≠ 0 → ∀ (n m : ℕ) (v : Fin n → d.L (subPt D P)) (w : Fin m → d.Ω D)
      (ω : d.Ω (subPt D P)),
    b * volAbs v * volAbs (Fin.cons ω (d.incΩ D P ∘ w) : Fin (m + 1) → d.Ω (subPt D P)) *
        d.κ D P = a * volAbs (d.incL D P ∘ v) * volAbs w * ‖d.res D P ω‖)

theorem incΩ_bijective_of_lJump {D : X →₀ ℤ} {P : X} (h : d.res D P = 0) :
    Function.Bijective (d.incΩ D P) := by
  refine ⟨d.incΩ_inj D P, fun y => ?_⟩
  have : y ∈ LinearMap.range (d.incΩ D P) := by
    rw [d.res_ker, h, LinearMap.ker_zero]; trivial
  exact this

theorem incL_bijective_of_omegaJump {D : X →₀ ℤ} {P : X} (h : d.lead D P = 0) :
    Function.Bijective (d.incL D P) := by
  refine ⟨d.incL_inj D P, fun y => ?_⟩
  have : y ∈ LinearMap.range (d.incL D P) := by
    rw [d.lead_ker, h, LinearMap.ker_zero]; trivial
  exact this

theorem exists_insFactor (D : X →₀ ℤ) (P : X) :
    ∃ c : ℝ, 0 < c ∧ ∀ a b : ℝ, d.IsoAt D P a b ↔ a = c * b := by
  rcases d.jump D P with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · obtain ⟨c, hc, hiff⟩ := lJump_iff (d.incL_inj D P) (d.lead_ker D P) hl
      (LinearEquiv.ofBijective (d.incΩ D P) (d.incΩ_bijective_of_lJump hr)) (d.κ_pos D P)
    refine ⟨c, hc, fun a b => ?_⟩
    rw [← hiff a b]
    exact ⟨fun h => h.1 hl, fun h => ⟨fun _ => h, fun h' => absurd hr h'⟩⟩
  · obtain ⟨c, hc, hiff⟩ := omegaJump_iff
      (LinearEquiv.ofBijective (d.incL D P) (d.incL_bijective_of_omegaJump hl))
      (d.incΩ_inj D P) (d.res_ker D P) hr (d.κ_pos D P)
    refine ⟨c, hc, fun a b => ?_⟩
    rw [← hiff a b]
    exact ⟨fun h => h.2 hr, fun h => ⟨fun h' => absurd hl h', fun _ => h⟩⟩

/-- The factor by which (iii) at `(D, P)` multiplies the metric. -/
def insFactor (D : X →₀ ℤ) (P : X) : ℝ := (d.exists_insFactor D P).choose

theorem insFactor_pos (D : X →₀ ℤ) (P : X) : 0 < d.insFactor D P :=
  (d.exists_insFactor D P).choose_spec.1

/-- **(iii) at `(D, P)` is the scalar relation `a = insFactor D P · b`.** -/
theorem isoAt_iff (D : X →₀ ℤ) (P : X) (a b : ℝ) :
    d.IsoAt D P a b ↔ a = d.insFactor D P * b :=
  (d.exists_insFactor D P).choose_spec.2 a b

/-- A **Theorem-1 metric system**: positive metrics `ν D` on all `λ(D)` for which every insertion
isomorphism (iii) is an isometry. -/
structure IsSystem (ν : (X →₀ ℤ) → ℝ) : Prop where
  pos : ∀ D, 0 < ν D
  iso : ∀ D P, d.IsoAt D P (ν D) (ν (subPt D P))

variable {d}

theorem IsSystem.step {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (D : X →₀ ℤ) (P : X) :
    ν D = d.insFactor D P * ν (subPt D P) :=
  (d.isoAt_iff D P _ _).1 (hν.iso D P)

/-- A positive multiple of a system is a system. -/
theorem IsSystem.smul {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) {c : ℝ} (hc : 0 < c) :
    d.IsSystem fun D => c * ν D := by
  refine ⟨fun D => mul_pos hc (hν.pos D), fun D P => (d.isoAt_iff D P _ _).2 ?_⟩
  rw [hν.step D P]
  ring

/-- Functions on divisors that are invariant under `D ↦ D − P` for all `D`, `P` are constant. -/
theorem const_of_subPt {β : Type*} {r : (X →₀ ℤ) → β} (h : ∀ D P, r D = r (subPt D P)) :
    ∀ D, r D = r 0 := by
  have hadd : ∀ (D : X →₀ ℤ) (P : X) (n : ℤ), r (D + Finsupp.single P n) = r D := by
    intro D P n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [h (D + Finsupp.single P ((k : ℤ) + 1)) P, subPt, add_sub_assoc,
        ← Finsupp.single_sub, add_sub_cancel_right, ih]
    | pred k ih =>
      rw [← ih, h (D + Finsupp.single P (-(k : ℤ))) P, subPt, add_sub_assoc,
        ← Finsupp.single_sub]
  intro D
  induction D using Finsupp.induction with
  | zero => rfl
  | single_add P n D _ _ ih =>
    rw [add_comm, hadd, ih]

/-- **Uniqueness in Theorem 1**: two Theorem-1 metric systems differ by one common positive
scalar. -/
theorem IsSystem.unique {ν ν' : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (hν' : d.IsSystem ν') :
    ∃ c : ℝ, 0 < c ∧ ∀ D, ν' D = c * ν D := by
  have hr : ∀ D P, ν' D / ν D = ν' (subPt D P) / ν (subPt D P) := by
    intro D P
    rw [hν.step D P, hν'.step D P, mul_div_mul_left _ _ (d.insFactor_pos D P).ne']
  refine ⟨ν' 0 / ν 0, div_pos (hν'.pos 0) (hν.pos 0), fun D => ?_⟩
  rw [← const_of_subPt hr D, div_mul_cancel₀ _ (hν.pos D).ne']

/-- A system is determined by its value on `λ(RΓ(X, O))`. -/
theorem IsSystem.eq_of_base {ν ν' : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (hν' : d.IsSystem ν')
    (h0 : ν 0 = ν' 0) : ν = ν' := by
  obtain ⟨c, -, hc⟩ := hν.unique hν'
  have : c = 1 := by
    have := hc 0
    rw [h0] at this
    have hp := hν'.pos 0
    field_simp at this
    linarith [this]
  funext D
  rw [hc D, this, one_mul]

/-- **The square identity.** In a system, inserting two points in either order gives the same
metric: `insFactor D P · insFactor (D − P) P' = insFactor D P' · insFactor (D − P') P`. -/
theorem isSystem_square {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (D : X →₀ ℤ) (P P' : X) :
    d.insFactor D P * d.insFactor (subPt D P) P' = d.insFactor D P' * d.insFactor (subPt D P') P := by
  have hcomm : subPt (subPt D P) P' = subPt (subPt D P') P := by
    simp only [subPt]; abel
  have h1 := hν.step D P
  have h2 := hν.step (subPt D P) P'
  have h3 := hν.step D P'
  have h4 := hν.step (subPt D P') P
  rw [hcomm] at h2
  have hpos := hν.pos (subPt (subPt D P') P)
  rw [h2] at h1
  rw [h4] at h3
  have : (d.insFactor D P * d.insFactor (subPt D P) P') * ν (subPt (subPt D P') P) =
      (d.insFactor D P' * d.insFactor (subPt D P') P) * ν (subPt (subPt D P') P) := by
    rw [mul_assoc, mul_assoc, ← h1, ← h3]
  exact mul_right_cancel₀ hpos.ne' this

/-! ### Chains of insertions -/

/-- `volAbs` of the empty family in a zero space is `1` (`Λ⁰ 0 = ℂ`, `∧∅ = 1`). -/
theorem _root_.ArithCoh.Theta.LambdaLine.volAbs_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : finrank ℂ V = 0) (v : Fin 0 → V) : volAbs v = 1 := by
  haveI : IsEmpty (Fin (finrank ℂ V)) := by rw [h]; infer_instance
  rw [volAbs, dif_pos h.symm, Basis.det_apply, Matrix.det_isEmpty, norm_one]

/-- The descending chain `E 0 = D`, `E (m + 1) = E m − Q m`. -/
def chainDiv (D : X →₀ ℤ) (Q : ℕ → X) : ℕ → (X →₀ ℤ)
  | 0 => D
  | m + 1 => subPt (chainDiv D Q m) (Q m)

/-- The family built along a chain of `Ω`-jumps: `F 0 = ∅`, `F (m + 1) = (ω m, incΩ (F m))`. -/
def chainFamily (d : InsertionData X AL AΩ) (D : X →₀ ℤ) (Q : ℕ → X)
    (ω : ∀ m, d.Ω (chainDiv D Q (m + 1))) : ∀ m, Fin m → d.Ω (chainDiv D Q m)
  | 0 => Fin.elim0
  | m + 1 => Fin.cons (ω m) (d.incΩ (chainDiv D Q m) (Q m) ∘ chainFamily d D Q ω m)

/-- **The metric along a chain of `Ω`-jumps with no sections.** Starting at `D` with `Ω(D) = 0`
and removing `Q 0, …, Q (k − 1)`, every step an `Ω`-jump and every `L(E m) = 0`: for any choice
of `ω m ∈ Ω(E (m + 1))`,

  `ν(E k) · |det F k| · Π_{m<k} κ(E m, Q m) = ν(D) · Π_{m<k} |res_m (ω m)|`.

(For Faltings p.402 read upwards: `E k = −Q`, `D = P₁ + … + P_g − Q`, `res_m` = evaluation at the
removed point.) -/
theorem IsSystem.chain {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (D : X →₀ ℤ) (Q : ℕ → X)
    (ω : ∀ m, d.Ω (chainDiv D Q (m + 1))) (hΩ : finrank ℂ (d.Ω D) = 0) :
    ∀ k : ℕ, (∀ m ≤ k, finrank ℂ (d.L (chainDiv D Q m)) = 0) →
      (∀ m < k, d.res (chainDiv D Q m) (Q m) ≠ 0) →
      ν (chainDiv D Q k) * volAbs (chainFamily d D Q ω k) *
          ∏ m ∈ Finset.range k, d.κ (chainDiv D Q m) (Q m) =
        ν D * ∏ m ∈ Finset.range k, ‖d.res (chainDiv D Q m) (Q m) (ω m)‖ := by
  intro k
  induction k with
  | zero =>
    intro _ _
    simp only [Finset.range_zero, Finset.prod_empty, mul_one]
    change ν D * volAbs (Fin.elim0 : Fin 0 → d.Ω D) = ν D
    rw [volAbs_zero hΩ, mul_one]
  | succ k ih =>
    intro hL hres
    have ih' := ih (fun m hm => hL m (by omega)) (fun m hm => hres m (by omega))
    have hiso := (hν.iso (chainDiv D Q k) (Q k)).2 (hres k (by omega)) 0 k Fin.elim0
      (chainFamily d D Q ω k) (ω k)
    have hL1 : finrank ℂ (d.L (subPt (chainDiv D Q k) (Q k))) = 0 := hL (k + 1) le_rfl
    have hL0 : finrank ℂ (d.L (chainDiv D Q k)) = 0 := hL k (by omega)
    rw [volAbs_zero hL1, volAbs_zero hL0, mul_one, mul_one] at hiso
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hF : chainFamily d D Q ω (k + 1) =
        Fin.cons (ω k) (d.incΩ (chainDiv D Q k) (Q k) ∘ chainFamily d D Q ω k) := rfl
    have hE : chainDiv D Q (k + 1) = subPt (chainDiv D Q k) (Q k) := rfl
    rw [hF]
    calc ν (chainDiv D Q (k + 1)) *
          volAbs (Fin.cons (ω k) (d.incΩ (chainDiv D Q k) (Q k) ∘ chainFamily d D Q ω k) :
            Fin (k + 1) → d.Ω (subPt (chainDiv D Q k) (Q k))) *
          ((∏ m ∈ Finset.range k, d.κ (chainDiv D Q m) (Q m)) * d.κ (chainDiv D Q k) (Q k))
        = (ν (subPt (chainDiv D Q k) (Q k)) *
            volAbs (Fin.cons (ω k) (d.incΩ (chainDiv D Q k) (Q k) ∘ chainFamily d D Q ω k) :
              Fin (k + 1) → d.Ω (subPt (chainDiv D Q k) (Q k))) * d.κ (chainDiv D Q k) (Q k)) *
            ∏ m ∈ Finset.range k, d.κ (chainDiv D Q m) (Q m) := by rw [hE]; ring
      _ = (ν (chainDiv D Q k) * volAbs (chainFamily d D Q ω k) *
            ∏ m ∈ Finset.range k, d.κ (chainDiv D Q m) (Q m)) *
            ‖d.res (chainDiv D Q k) (Q k) (ω k)‖ := by rw [hiso]; ring
      _ = _ := by rw [ih']; ring

/-- An `L`-jump into a space with one section and no `Ω`: for `s ∈ L(E)`,
`ν(E) · |det s| = ν(E − R) · κ(E, R) · |lead_R s|`. -/
theorem IsSystem.lJump_one {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (E : X →₀ ℤ) (R : X)
    (hΩ : finrank ℂ (d.Ω E) = 0) (hL : finrank ℂ (d.L E) = 1)
    (hR : finrank ℂ (d.L (subPt E R)) = 0) (s : d.L E) :
    ν E * volAbs (fun _ : Fin 1 => s) = ν (subPt E R) * d.κ E R * ‖d.lead E R s‖ := by
  have hlead : d.lead E R ≠ 0 := by
    intro h0
    have hb := d.incL_bijective_of_omegaJump h0
    have := LinearMap.finrank_range_of_inj (d.incL_inj E R)
    rw [LinearMap.range_eq_top.2 hb.2, finrank_top, hL, hR] at this
    exact one_ne_zero this
  have hres : d.res E R = 0 := by
    rcases d.jump E R with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h hlead
  have hΩR : finrank ℂ (d.Ω (subPt E R)) = 0 := by
    have hb := d.incΩ_bijective_of_lJump hres
    have := LinearMap.finrank_range_of_inj (d.incΩ_inj E R)
    rw [LinearMap.range_eq_top.2 hb.2, finrank_top, hΩ] at this
    exact this
  have hiso := (hν.iso E R).1 hlead 0 0 Fin.elim0 s Fin.elim0
  rw [volAbs_zero hΩ, volAbs_zero hR, volAbs_zero hΩR, mul_one, mul_one, mul_one] at hiso
  have hfam : (Fin.cons s (d.incL E R ∘ Fin.elim0) : Fin 1 → d.L E) = fun _ => s := by
    funext k
    rw [Fin.fin_one_eq_zero k]
    rfl
  rw [hfam] at hiso
  exact hiso

/-- **The one-point move in degree `g − 1`** (the core of T1-Θ / T1-i, Faltings p.396–397, in the
form of a single swap). Let `E` have a one-dimensional `L(E)` (containing `s`), `Ω(E) = 0`, and
`L(E − P) = L(E − P') = 0`. Then the insertions at `P` and `P'` are both `L`-jumps and

  `ν(E − P') · κ(E, P') · |lead_{P'} s| = ν(E − P) · κ(E, P) · |lead_P s|`.

So, for `D = E − P'` of degree `g − 1` without sections, the metric on `λ(D) = ℂ` changes under
`D ↦ D + P' − P` by the ratio of the norms of the section `s` of `O(E)` at `P` and at `P'`. -/
theorem IsSystem.swap {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (E : X →₀ ℤ) (P P' : X)
    (hΩ : finrank ℂ (d.Ω E) = 0) (hL : finrank ℂ (d.L E) = 1)
    (hLP : finrank ℂ (d.L (subPt E P)) = 0) (hLP' : finrank ℂ (d.L (subPt E P')) = 0)
    (s : d.L E) :
    ν (subPt E P') * d.κ E P' * ‖d.lead E P' s‖ = ν (subPt E P) * d.κ E P * ‖d.lead E P s‖ := by
  rw [← hν.lJump_one E P' hΩ hL hLP' s, ← hν.lJump_one E P hΩ hL hLP s]

end InsertionData

end ArithCoh.Theta.LambdaLine
