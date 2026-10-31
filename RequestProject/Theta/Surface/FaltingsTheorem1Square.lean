module

public import RequestProject.Theta.Surface.FaltingsTheorem1Existence

/-!
# The square identity from local compatibilities (all four jump types)

For `P ≠ P'` the two ways of going from `λ(D)` to `λ(D − P − P')` give the same metric (the
square identity, hence a system by `exists_system`) as soon as the following local data are
compatible (`SquareCompat`):

* the inclusions commute (`cL`, `cΩ`), up to the identification `D − P − P' = D − P' − P`;
* the leading (resp. residue) coefficient at `P'` does not change when `P` is removed (`lL1`,
  `lL2`, `rΩ1`, `rΩ2`) — true for `P ≠ P'` since only the germ at `P'` matters;
* **the residue relation** `lead_P f · res_P ω + lead_{P'} f · res_{P'} ω = 0` for `f ∈ L(D)`,
  `ω ∈ Ω(D − P − P')` — the residue theorem for the form `f ω` (simple poles at `P`, `P'` only);
* the fibre weights satisfy `κ(D,P) κ(D−P,P') = κ(D,P') κ(D−P',P)` — from `G(P,P') = G(P',P)`.

`square_of_compat` treats the cases `(L,L)`, `(Ω,Ω)`, `(L,Ω | Ω,L)` (direct), `(L,Ω | L,Ω)` (the
residue relation) and `(Ω,L | Ω,L)` (impossible); `(Ω,L | L,Ω)` is the mirror of the third case.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Module

namespace ArithCoh.Theta.LambdaLine

namespace InsertionData

variable {X : Type*} {AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ]
  [Module ℂ AΩ] (d : InsertionData X AL AΩ)

theorem subPt_comm (D : X →₀ ℤ) (P P' : X) :
    subPt (subPt D P) P' = subPt (subPt D P') P := by
  simp only [subPt]; abel

/-- `L(E) = L(E')` for `E = E'`. -/
def eqL {E E' : X →₀ ℤ} (h : E = E') : d.L E ≃ₗ[ℂ] d.L E' :=
  LinearEquiv.ofEq _ _ (congrArg d.L h)

/-- `Ω(E) = Ω(E')` for `E = E'`. -/
def eqΩ {E E' : X →₀ ℤ} (h : E = E') : d.Ω E ≃ₗ[ℂ] d.Ω E' :=
  LinearEquiv.ofEq _ _ (congrArg d.Ω h)

theorem volAbs_eqL {E E' : X →₀ ℤ} (h : E = E') {n : ℕ} (v : Fin n → d.L E) :
    volAbs (d.eqL h ∘ v) = volAbs v := by
  subst h; rfl

theorem volAbs_eqΩ {E E' : X →₀ ℤ} (h : E = E') {n : ℕ} (v : Fin n → d.Ω E) :
    volAbs (d.eqΩ h ∘ v) = volAbs v := by
  subst h; rfl

theorem volAbs_eqΩ_symm {E E' : X →₀ ℤ} (h : E = E') {n : ℕ} (v : Fin n → d.Ω E') :
    volAbs ((d.eqΩ h).symm ∘ v) = volAbs v := by
  subst h; rfl

theorem lead_incL (D : X →₀ ℤ) (P : X) (x : d.L (subPt D P)) : d.lead D P (d.incL D P x) = 0 := by
  have : d.incL D P x ∈ LinearMap.ker (d.lead D P) := d.lead_ker D P ▸ ⟨x, rfl⟩
  exact this

theorem res_incΩ (D : X →₀ ℤ) (P : X) (w : d.Ω D) : d.res D P (d.incΩ D P w) = 0 := by
  have : d.incΩ D P w ∈ LinearMap.ker (d.res D P) := d.res_ker D P ▸ ⟨w, rfl⟩
  exact this

theorem res_eq_zero_of_lead {D : X →₀ ℤ} {P : X} (h : d.lead D P ≠ 0) : d.res D P = 0 := by
  rcases d.jump D P with ⟨_, h'⟩ | ⟨h', _⟩
  · exact h'
  · exact absurd h' h

theorem res_ne_zero_of_lead {D : X →₀ ℤ} {P : X} (h : d.lead D P = 0) : d.res D P ≠ 0 := by
  rcases d.jump D P with ⟨h', _⟩ | ⟨_, h'⟩
  · exact absurd h h'
  · exact h'

/-- The local compatibilities at `(D, P, P')`. -/
structure SquareCompat (D : X →₀ ℤ) (P P' : X) : Prop where
  cL : ∀ x : d.L (subPt (subPt D P) P'), d.incL D P (d.incL (subPt D P) P' x) =
    d.incL D P' (d.incL (subPt D P') P (d.eqL (subPt_comm D P P') x))
  cΩ : ∀ w : d.Ω D, d.eqΩ (subPt_comm D P P') (d.incΩ (subPt D P) P' (d.incΩ D P w)) =
    d.incΩ (subPt D P') P (d.incΩ D P' w)
  lL1 : ∀ x : d.L (subPt D P), d.lead D P' (d.incL D P x) = d.lead (subPt D P) P' x
  lL2 : ∀ y : d.L (subPt D P'), d.lead D P (d.incL D P' y) = d.lead (subPt D P') P y
  rΩ1 : ∀ ω : d.Ω (subPt D P), d.res (subPt D P') P
      (d.eqΩ (subPt_comm D P P') (d.incΩ (subPt D P) P' ω)) = d.res D P ω
  rΩ2 : ∀ ω : d.Ω (subPt D P'), d.res (subPt D P) P'
      ((d.eqΩ (subPt_comm D P P')).symm (d.incΩ (subPt D P') P ω)) = d.res D P' ω
  resid : ∀ (f : d.L D) (ω : d.Ω (subPt (subPt D P) P')),
    d.lead D P f * d.res (subPt D P') P (d.eqΩ (subPt_comm D P P') ω) +
      d.lead D P' f * d.res (subPt D P) P' ω = 0
  hκ : d.κ D P * d.κ (subPt D P) P' = d.κ D P' * d.κ (subPt D P') P

variable {d}

theorem isoAt_insFactor (D : X →₀ ℤ) (P : X) (b : ℝ) :
    d.IsoAt D P (d.insFactor D P * b) b :=
  (d.isoAt_iff D P _ _).2 rfl

private theorem cancel_K {c c' K Y k k' : ℝ} (hK : 0 < K) (h1 : c * K = Y * k)
    (h2 : c' * K = Y * k') (hk : k = k') : c = c' := by
  have : c * K = c' * K := by rw [h1, h2, hk]
  exact mul_right_cancel₀ hK.ne' this

/-- Case `(L, L)`. -/
theorem square_LL {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (h1 : d.lead D P ≠ 0) (h2 : d.lead (subPt D P) P' ≠ 0) (h3 : d.lead D P' ≠ 0)
    (h4 : d.lead (subPt D P') P ≠ 0) :
    d.insFactor D P * d.insFactor (subPt D P) P' =
      d.insFactor D P' * d.insFactor (subPt D P') P := by
  have hE := subPt_comm D P P'
  have I1 := (isoAt_insFactor (d := d) D P (d.insFactor (subPt D P) P' * 1)).1 h1
  have I2 := (isoAt_insFactor (d := d) (subPt D P) P' 1).1 h2
  have I3 := (isoAt_insFactor (d := d) D P' (d.insFactor (subPt D P') P * 1)).1 h3
  have I4 := (isoAt_insFactor (d := d) (subPt D P') P 1).1 h4
  obtain ⟨g, hg⟩ := exists_eq_one h1
  obtain ⟨f, hf⟩ := exists_eq_one h2
  obtain ⟨g', hg'⟩ := exists_eq_one h3
  obtain ⟨f', hf'⟩ := exists_eq_one h4
  set v'' := ⇑(finBasis ℂ (d.L (subPt (subPt D P) P')))
  set w := ⇑(finBasis ℂ (d.Ω D))
  have e2 := I2 _ _ v'' f (d.incΩ D P ∘ w)
  have e1 := I1 _ _ (Fin.cons f (d.incL (subPt D P) P' ∘ v'')) g w
  have e4 := I4 _ _ (d.eqL hE ∘ v'') f' (d.incΩ D P' ∘ w)
  have e3 := I3 _ _ (Fin.cons f' (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v''))) g' w
  rw [hf, norm_one, mul_one] at e2
  rw [hg, norm_one, mul_one] at e1
  rw [hf', norm_one, mul_one] at e4
  rw [hg', norm_one, mul_one] at e3
  have hY : volAbs (d.incΩ (subPt D P') P ∘ (d.incΩ D P' ∘ w)) =
      volAbs (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w)) := by
    rw [← d.volAbs_eqΩ hE (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w))]
    congr 1
    funext k
    exact (hc.cΩ (w k)).symm
  have hv : volAbs (d.eqL hE ∘ v'') = volAbs v'' := d.volAbs_eqL hE v''
  set ι := (d.incL D P).comp (d.incL (subPt D P) P')
  have hι : Function.Injective ι := (d.incL_inj D P).comp (d.incL_inj _ P')
  have hker : LinearMap.range ι = LinearMap.ker (d.lead D P) ⊓ LinearMap.ker (d.lead D P') := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨d.lead_incL D P _, ?_⟩
      change d.lead D P' (d.incL D P (d.incL (subPt D P) P' y)) = 0
      rw [hc.lL1, d.lead_incL]
    · rintro ⟨hx1, hx2⟩
      rw [← d.lead_ker] at hx1
      obtain ⟨y, rfl⟩ := hx1
      have : y ∈ LinearMap.ker (d.lead (subPt D P) P') := by
        change _ = _; rw [← hc.lL1]; exact hx2
      rw [← d.lead_ker] at this
      obtain ⟨z, rfl⟩ := this
      exact ⟨z, rfl⟩
  have h12 : d.lead D P (d.incL D P f) = 0 := d.lead_incL D P f
  have h22 : d.lead D P' (d.incL D P f) = 1 := by rw [hc.lL1, hf]
  obtain ⟨K, hK, hcons⟩ := volAbs_cons₂ hι hker hg h12 h22
  have hX1 : volAbs (Fin.cons g (d.incL D P ∘ Fin.cons f (d.incL (subPt D P) P' ∘ v'')) :
      Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1 + 1) → d.L D) = K := by
    rw [Fin.comp_cons]
    have := hcons _ v'' g (d.incL D P f)
    rw [volAbs_finBasis, h12, h22, hg] at this
    simpa using this
  have hX2 : volAbs (Fin.cons g' (d.incL D P' ∘ Fin.cons f' (d.incL (subPt D P') P ∘
      (d.eqL hE ∘ v''))) : Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1 + 1) → d.L D) = K := by
    rw [Fin.comp_cons]
    have hfam : (d.incL D P' ∘ (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v''))) = ι ∘ v'' := by
      funext k; exact (hc.cL (v'' k)).symm
    rw [hfam]
    have := hcons _ v'' g' (d.incL D P' f')
    have hl1 : d.lead D P (d.incL D P' f') = 1 := by rw [hc.lL2, hf']
    have hl2 : d.lead D P' (d.incL D P' f') = 0 := d.lead_incL D P' f'
    rw [volAbs_finBasis, hl1, hl2, hg'] at this
    simpa using this
  rw [hX1, volAbs_finBasis, mul_one] at e1
  rw [hX2, volAbs_finBasis, mul_one] at e3
  rw [volAbs_finBasis] at e2
  rw [hv, volAbs_finBasis, hY] at e4
  refine cancel_K hK (Y := volAbs (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w)))
    (k := d.κ D P * d.κ (subPt D P) P') (k' := d.κ D P' * d.κ (subPt D P') P) ?_ ?_ hc.hκ
  · rw [mul_one] at e1; rw [e2] at e1; rw [e1]; ring
  · rw [mul_one] at e3; rw [e4] at e3; rw [e3]; ring

/-- Case `(Ω, Ω)`. -/
theorem square_ΩΩ {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (h1 : d.lead D P = 0) (h2 : d.lead (subPt D P) P' = 0) (h3 : d.lead D P' = 0)
    (h4 : d.lead (subPt D P') P = 0) :
    d.insFactor D P * d.insFactor (subPt D P) P' =
      d.insFactor D P' * d.insFactor (subPt D P') P := by
  have hE := subPt_comm D P P'
  have I1 := (isoAt_insFactor (d := d) D P (d.insFactor (subPt D P) P' * 1)).2
    (d.res_ne_zero_of_lead h1)
  have I2 := (isoAt_insFactor (d := d) (subPt D P) P' 1).2 (d.res_ne_zero_of_lead h2)
  have I3 := (isoAt_insFactor (d := d) D P' (d.insFactor (subPt D P') P * 1)).2
    (d.res_ne_zero_of_lead h3)
  have I4 := (isoAt_insFactor (d := d) (subPt D P') P 1).2 (d.res_ne_zero_of_lead h4)
  obtain ⟨ω₁, hω₁⟩ := exists_eq_one (d.res_ne_zero_of_lead h1)
  obtain ⟨ω₂, hω₂⟩ := exists_eq_one (d.res_ne_zero_of_lead h2)
  obtain ⟨ω₃, hω₃⟩ := exists_eq_one (d.res_ne_zero_of_lead h3)
  obtain ⟨ω₄, hω₄⟩ := exists_eq_one (d.res_ne_zero_of_lead h4)
  set v'' := ⇑(finBasis ℂ (d.L (subPt (subPt D P) P')))
  set w := ⇑(finBasis ℂ (d.Ω D))
  have e2 := I2 _ _ v'' (Fin.cons ω₁ (d.incΩ D P ∘ w)) ω₂
  have e1 := I1 _ _ (d.incL (subPt D P) P' ∘ v'') w ω₁
  have e4 := I4 _ _ (d.eqL hE ∘ v'') (Fin.cons ω₃ (d.incΩ D P' ∘ w)) ω₄
  have e3 := I3 _ _ (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v'')) w ω₃
  rw [hω₂, norm_one, mul_one, mul_one] at e2
  rw [hω₁, norm_one, mul_one, mul_one, ← e2] at e1
  rw [hω₄, norm_one, mul_one, mul_one] at e4
  rw [hω₃, norm_one, mul_one, mul_one, ← e4] at e3
  have hM : volAbs (d.incL D P' ∘ (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v''))) =
      volAbs (d.incL D P ∘ (d.incL (subPt D P) P' ∘ v'')) := by
    congr 1; funext k; exact (hc.cL (v'' k)).symm
  rw [hM, d.volAbs_eqL hE] at e3
  -- the two `Ω`-volumes on `Ω(D − P − P')`
  set ι := (d.incΩ (subPt D P) P').comp (d.incΩ D P)
  set ℓ₁ := d.res (subPt D P) P'
  set ℓ₂ := (d.res (subPt D P') P).comp (d.eqΩ hE).toLinearMap
  have hℓ₂ : ∀ x, ℓ₂ x = d.res (subPt D P') P (d.eqΩ hE x) := fun _ => rfl
  have hι : Function.Injective ι := (d.incΩ_inj _ P').comp (d.incΩ_inj D P)
  have hker : LinearMap.range ι = LinearMap.ker ℓ₁ ⊓ LinearMap.ker ℓ₂ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨d.res_incΩ _ P' _, ?_⟩
      change d.res (subPt D P') P (d.eqΩ hE (d.incΩ (subPt D P) P' (d.incΩ D P y))) = 0
      rw [hc.rΩ1, d.res_incΩ]
    · rintro ⟨hx1, hx2⟩
      rw [← d.res_ker] at hx1
      obtain ⟨y, rfl⟩ := hx1
      have : y ∈ LinearMap.ker (d.res D P) := by
        change _ = _; rw [← hc.rΩ1]; exact hx2
      rw [← d.res_ker] at this
      obtain ⟨z, rfl⟩ := this
      exact ⟨z, rfl⟩
  have h12 : ℓ₁ (d.incΩ (subPt D P) P' ω₁) = 0 := d.res_incΩ _ P' ω₁
  have h22 : ℓ₂ (d.incΩ (subPt D P) P' ω₁) = 1 := by rw [hℓ₂, hc.rΩ1, hω₁]
  obtain ⟨K, hK, hcons⟩ := volAbs_cons₂ hι hker hω₂ h12 h22
  have hZ1 : volAbs (Fin.cons ω₂ (d.incΩ (subPt D P) P' ∘ Fin.cons ω₁ (d.incΩ D P ∘ w)) :
      Fin (finrank ℂ (d.Ω D) + 1 + 1) → d.Ω (subPt (subPt D P) P')) = K := by
    rw [Fin.comp_cons]
    have := hcons _ w ω₂ (d.incΩ (subPt D P) P' ω₁)
    rw [volAbs_finBasis, h12, h22, hω₂] at this
    simpa using this
  have hZ2 : volAbs (Fin.cons ω₄ (d.incΩ (subPt D P') P ∘ Fin.cons ω₃ (d.incΩ D P' ∘ w)) :
      Fin (finrank ℂ (d.Ω D) + 1 + 1) → d.Ω (subPt (subPt D P') P)) = K := by
    rw [← d.volAbs_eqΩ_symm hE, Fin.comp_cons, Fin.comp_cons, Fin.comp_cons]
    have hfam : ((d.eqΩ hE).symm ∘ (d.incΩ (subPt D P') P ∘ (d.incΩ D P' ∘ w))) = ι ∘ w := by
      funext k
      exact (LinearEquiv.symm_apply_eq _).2 (hc.cΩ (w k)).symm
    rw [hfam]
    have := hcons _ w ((d.eqΩ hE).symm ω₄) ((d.eqΩ hE).symm (d.incΩ (subPt D P') P ω₃))
    have ha : ℓ₂ ((d.eqΩ hE).symm (d.incΩ (subPt D P') P ω₃)) = 0 := by
      rw [hℓ₂, LinearEquiv.apply_symm_apply, d.res_incΩ]
    have hb : ℓ₁ ((d.eqΩ hE).symm (d.incΩ (subPt D P') P ω₃)) = 1 := by
      change d.res (subPt D P) P' _ = 1; rw [hc.rΩ2, hω₃]
    have hc' : ℓ₂ ((d.eqΩ hE).symm ω₄) = 1 := by rw [hℓ₂, LinearEquiv.apply_symm_apply, hω₄]
    rw [volAbs_finBasis, ha, hb, hc'] at this
    simpa using this
  rw [hZ1, volAbs_finBasis] at e1
  rw [hZ2, volAbs_finBasis] at e3
  rw [volAbs_finBasis, mul_one] at e1 e3
  set M := volAbs (d.incL D P ∘ (d.incL (subPt D P) P' ∘ v''))
  have hM0 : 0 < M := by
    by_contra hneg
    have hM : M = 0 := le_antisymm (not_lt.1 hneg) (volAbs_nonneg _)
    rw [hM] at e1
    have := mul_pos (mul_pos hK (d.κ_pos (subPt D P) P')) (d.κ_pos D P)
    nlinarith
  refine cancel_K hM0 (Y := K) (k := d.κ D P * d.κ (subPt D P) P')
    (k' := d.κ D P' * d.κ (subPt D P') P) ?_ ?_ hc.hκ
  · rw [mul_one] at e1; rw [← e1]; ring
  · rw [mul_one] at e3; rw [← e3]; ring

/-- `range (incL D P ∘ incL (D − P) P') = ker (lead D P)` when the second step is an `Ω`-jump. -/
theorem range_incL_comp_of {D : X →₀ ℤ} {P P' : X} (h2 : d.lead (subPt D P) P' = 0) :
    LinearMap.range ((d.incL D P).comp (d.incL (subPt D P) P')) =
      LinearMap.ker (d.lead D P) := by
  rw [LinearMap.range_comp, LinearMap.range_eq_top.2 (d.incL_bijective_of_omegaJump h2).2,
    Submodule.map_top, d.lead_ker]

/-- Case `(L, Ω | Ω, L)`. -/
theorem square_LΩ_ΩL {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (h1 : d.lead D P ≠ 0) (h2 : d.lead (subPt D P) P' = 0) (h3 : d.lead D P' = 0)
    (h4 : d.lead (subPt D P') P ≠ 0) :
    d.insFactor D P * d.insFactor (subPt D P) P' =
      d.insFactor D P' * d.insFactor (subPt D P') P := by
  have hE := subPt_comm D P P'
  have I1 := (isoAt_insFactor (d := d) D P (d.insFactor (subPt D P) P' * 1)).1 h1
  have I2 := (isoAt_insFactor (d := d) (subPt D P) P' 1).2 (d.res_ne_zero_of_lead h2)
  have I3 := (isoAt_insFactor (d := d) D P' (d.insFactor (subPt D P') P * 1)).2
    (d.res_ne_zero_of_lead h3)
  have I4 := (isoAt_insFactor (d := d) (subPt D P') P 1).1 h4
  obtain ⟨g, hg⟩ := exists_eq_one h1
  obtain ⟨ω, hω⟩ := exists_eq_one (d.res_ne_zero_of_lead h2)
  obtain ⟨g', hg'⟩ := (d.incL_bijective_of_omegaJump h3).2 g
  obtain ⟨ω', hω'⟩ := (d.incΩ_bijective_of_lJump (d.res_eq_zero_of_lead h4)).2 (d.eqΩ hE ω)
  have hlg' : d.lead (subPt D P') P g' = 1 := by rw [← hc.lL2, hg', hg]
  have hrω' : d.res D P' ω' = 1 := by
    rw [← hc.rΩ2, hω', LinearEquiv.symm_apply_apply, hω]
  set v'' := ⇑(finBasis ℂ (d.L (subPt (subPt D P) P')))
  set w := ⇑(finBasis ℂ (d.Ω D))
  have e2 := I2 _ _ v'' (d.incΩ D P ∘ w) ω
  have e1 := I1 _ _ (d.incL (subPt D P) P' ∘ v'') g w
  have e4 := I4 _ _ (d.eqL hE ∘ v'') g' (Fin.cons ω' (d.incΩ D P' ∘ w))
  have e3 := I3 _ _ (Fin.cons g' (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v''))) w ω'
  rw [hω, norm_one, mul_one, mul_one] at e2
  rw [hg, norm_one, mul_one, mul_one, ← e2] at e1
  rw [hlg', norm_one, mul_one, mul_one] at e4
  rw [hrω', norm_one, mul_one, mul_one] at e3
  rw [e4] at e3
  -- the `L`-volume on `L(D)`
  have hX : volAbs (d.incL D P' ∘ Fin.cons g' (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v''))) =
      volAbs (Fin.cons g (d.incL D P ∘ (d.incL (subPt D P) P' ∘ v'')) :
        Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1) → d.L D) := by
    rw [Fin.comp_cons, hg']
    congr 2; funext k; exact (hc.cL (v'' k)).symm
  -- the `Ω`-volume on `Ω(D − P' − P)`
  have hZ : volAbs (d.incΩ (subPt D P') P ∘ Fin.cons ω' (d.incΩ D P' ∘ w)) =
      volAbs (Fin.cons ω (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w)) :
        Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt (subPt D P) P')) := by
    rw [← d.volAbs_eqΩ hE, Fin.comp_cons, Fin.comp_cons, hω']
    congr 2; funext k; exact (hc.cΩ (w k)).symm
  rw [hX] at e3
  rw [hZ] at e3
  obtain ⟨K, hK, hcons⟩ := volAbs_cons (i := (d.incL D P).comp (d.incL (subPt D P) P'))
    ((d.incL_inj D P).comp (d.incL_inj (subPt D P) P')) (d.range_incL_comp_of h2) h1
  have hX' : volAbs (Fin.cons g (d.incL D P ∘ (d.incL (subPt D P) P' ∘ v'')) :
      Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1) → d.L D) = K := by
    have := hcons _ v'' g
    rw [volAbs_finBasis, hg, norm_one, mul_one, mul_one] at this
    exact this
  rw [hX', volAbs_finBasis, mul_one] at e1 e3
  rw [d.volAbs_eqL hE, volAbs_finBasis] at e3
  refine cancel_K hK (Y := volAbs (Fin.cons ω (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w)) :
        Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt (subPt D P) P')))
    (k := d.κ D P * d.κ (subPt D P) P') (k' := d.κ D P' * d.κ (subPt D P') P) ?_ ?_ hc.hκ
  · rw [e1, volAbs_finBasis]; ring
  · linarith [e3]

/-- Case `(L, Ω | L, Ω)`: here the residue relation is used. -/
theorem square_LΩ_LΩ {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (h1 : d.lead D P ≠ 0) (h2 : d.lead (subPt D P) P' = 0) (h3 : d.lead D P' ≠ 0)
    (h4 : d.lead (subPt D P') P = 0) :
    d.insFactor D P * d.insFactor (subPt D P) P' =
      d.insFactor D P' * d.insFactor (subPt D P') P := by
  have hE := subPt_comm D P P'
  have I1 := (isoAt_insFactor (d := d) D P (d.insFactor (subPt D P) P' * 1)).1 h1
  have I2 := (isoAt_insFactor (d := d) (subPt D P) P' 1).2 (d.res_ne_zero_of_lead h2)
  have I3 := (isoAt_insFactor (d := d) D P' (d.insFactor (subPt D P') P * 1)).1 h3
  have I4 := (isoAt_insFactor (d := d) (subPt D P') P 1).2 (d.res_ne_zero_of_lead h4)
  obtain ⟨g, hg⟩ := exists_eq_one h1
  obtain ⟨ω, hω⟩ := exists_eq_one (d.res_ne_zero_of_lead h2)
  have hres := hc.resid g ω
  rw [hg, hω, one_mul, mul_one] at hres
  have hrl : ‖d.res (subPt D P') P (d.eqΩ hE ω)‖ = ‖d.lead D P' g‖ := by
    rw [eq_neg_of_add_eq_zero_left hres, norm_neg]
  have hl0 : d.lead D P' g ≠ 0 := by
    intro h0
    have hg0 : g ∈ LinearMap.ker (d.lead D P') := h0
    rw [← d.lead_ker] at hg0
    obtain ⟨y, rfl⟩ := hg0
    obtain ⟨z, rfl⟩ := (d.incL_bijective_of_omegaJump h4).2 y
    have := hc.cL ((d.eqL hE).symm z)
    rw [LinearEquiv.apply_symm_apply] at this
    rw [← this, d.lead_incL] at hg
    exact zero_ne_one hg
  have hlpos : 0 < ‖d.lead D P' g‖ := norm_pos_iff.2 hl0
  set v'' := ⇑(finBasis ℂ (d.L (subPt (subPt D P) P')))
  set w := ⇑(finBasis ℂ (d.Ω D))
  have e2 := I2 _ _ v'' (d.incΩ D P ∘ w) ω
  have e1 := I1 _ _ (d.incL (subPt D P) P' ∘ v'') g w
  have e4 := I4 _ _ (d.eqL hE ∘ v'') (d.incΩ D P' ∘ w) (d.eqΩ hE ω)
  have e3 := I3 _ _ (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v'')) g w
  rw [hω, norm_one, mul_one, mul_one] at e2
  rw [hg, norm_one, mul_one, mul_one, ← e2] at e1
  rw [mul_one, hrl] at e4
  rw [mul_one] at e3
  have hX : volAbs (Fin.cons g (d.incL D P' ∘ (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v''))) :
      Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1) → d.L D) =
      volAbs (Fin.cons g (d.incL D P ∘ (d.incL (subPt D P) P' ∘ v'')) :
        Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1) → d.L D) := by
    congr 2; funext k; exact (hc.cL (v'' k)).symm
  have hZ : volAbs (Fin.cons (d.eqΩ hE ω) (d.incΩ (subPt D P') P ∘ (d.incΩ D P' ∘ w)) :
      Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt (subPt D P') P)) =
      volAbs (Fin.cons ω (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w)) :
        Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt (subPt D P) P')) := by
    rw [← d.volAbs_eqΩ hE, Fin.comp_cons]
    congr 2; funext k; exact (hc.cΩ (w k)).symm
  rw [hX] at e3
  rw [hZ, d.volAbs_eqL hE] at e4
  obtain ⟨K, hK, hcons⟩ := volAbs_cons (i := (d.incL D P).comp (d.incL (subPt D P) P'))
    ((d.incL_inj D P).comp (d.incL_inj (subPt D P) P')) (d.range_incL_comp_of h2) h1
  have hX' : volAbs (Fin.cons g (d.incL D P ∘ (d.incL (subPt D P) P' ∘ v'')) :
      Fin (finrank ℂ (d.L (subPt (subPt D P) P')) + 1) → d.L D) = K := by
    have := hcons _ v'' g
    rw [volAbs_finBasis, hg, norm_one, mul_one, mul_one] at this
    exact this
  rw [hX', volAbs_finBasis, mul_one] at e1 e3
  rw [volAbs_finBasis] at e4
  set Z := volAbs (Fin.cons ω (d.incΩ (subPt D P) P' ∘ (d.incΩ D P ∘ w)) :
        Fin (finrank ℂ (d.Ω D) + 1) → d.Ω (subPt (subPt D P) P'))
  set A := d.insFactor (subPt D P') P * volAbs (d.incL (subPt D P') P ∘ (d.eqL hE ∘ v'')) *
    volAbs (d.incΩ D P' ∘ w)
  -- e3 : c₃ c₄ K = A κ₃ ‖l‖ ; e4 : Z κ₄ = A ‖l‖
  have e3' : d.insFactor D P' * d.insFactor (subPt D P') P * K * ‖d.lead D P' g‖ =
      Z * (d.κ D P' * d.κ (subPt D P') P) * ‖d.lead D P' g‖ := by
    have : 1 * 1 * Z * d.κ (subPt D P') P = A * ‖d.lead D P' g‖ := e4
    calc _ = (A * d.κ D P' * ‖d.lead D P' g‖) * ‖d.lead D P' g‖ := by rw [← e3]
      _ = (A * ‖d.lead D P' g‖) * d.κ D P' * ‖d.lead D P' g‖ := by ring
      _ = _ := by rw [← this]; ring
  have e3'' := mul_right_cancel₀ hlpos.ne' e3'
  refine cancel_K hK (Y := Z)
    (k := d.κ D P * d.κ (subPt D P) P') (k' := d.κ D P' * d.κ (subPt D P') P) ?_ e3'' hc.hκ
  · rw [e1, volAbs_finBasis]; ring

/-- An `Ω`-jump at `(D, P)` forces an `Ω`-jump at `(D − P', P)`. -/
theorem lead_sub_eq_zero {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (h : d.lead D P = 0) : d.lead (subPt D P') P = 0 := by
  ext y
  rw [← hc.lL2, h, LinearMap.zero_apply, LinearMap.zero_apply]

theorem lead_sub_eq_zero' {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (h : d.lead D P' = 0) : d.lead (subPt D P) P' = 0 := by
  ext y
  rw [← hc.lL1, h, LinearMap.zero_apply, LinearMap.zero_apply]

open Classical in
theorem finrank_L_step (D : X →₀ ℤ) (P : X) :
    finrank ℂ (d.L D) = finrank ℂ (d.L (subPt D P)) + if d.lead D P = 0 then 0 else 1 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (d.lead D P)
  rw [← d.lead_ker, LinearMap.finrank_range_of_inj (d.incL_inj D P)] at hrn
  have hr : finrank ℂ (LinearMap.range (d.lead D P)) = if d.lead D P = 0 then 0 else 1 := by
    split_ifs with h
    · rw [h, LinearMap.range_zero, finrank_bot]
    · have hle : finrank ℂ (LinearMap.range (d.lead D P)) ≤ 1 :=
        (Submodule.finrank_le _).trans (by simp)
      have hne : finrank ℂ (LinearMap.range (d.lead D P)) ≠ 0 := by
        rw [Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]; exact h
      omega
  omega

/-- **The square identity at `(D, P, P')`** from the local compatibilities in both orders. -/
theorem square_of_compat {D : X →₀ ℤ} {P P' : X} (hc : d.SquareCompat D P P')
    (hc' : d.SquareCompat D P' P) :
    d.insFactor D P * d.insFactor (subPt D P) P' =
      d.insFactor D P' * d.insFactor (subPt D P') P := by
  classical
  have hdim : finrank ℂ (d.L (subPt (subPt D P) P')) = finrank ℂ (d.L (subPt (subPt D P') P)) :=
    by rw [subPt_comm]
  have d1 := d.finrank_L_step D P
  have d2 := d.finrank_L_step (subPt D P) P'
  have d3 := d.finrank_L_step D P'
  have d4 := d.finrank_L_step (subPt D P') P
  by_cases h1 : d.lead D P = 0 <;> by_cases h2 : d.lead (subPt D P) P' = 0 <;>
    by_cases h3 : d.lead D P' = 0 <;> by_cases h4 : d.lead (subPt D P') P = 0 <;>
    simp only [h1, h2, h3, h4, if_true, if_false] at d1 d2 d3 d4
  all_goals first
    | omega
    | exact absurd (lead_sub_eq_zero hc h1) h4
    | exact absurd (lead_sub_eq_zero' hc h3) h2
    | exact square_ΩΩ hc h1 h2 h3 h4
    | exact square_LL hc h1 h2 h3 h4
    | exact square_LΩ_ΩL hc h1 h2 h3 h4
    | exact (square_LΩ_ΩL hc' h3 h4 h1 h2).symm
    | exact square_LΩ_LΩ hc h1 h2 h3 h4

variable (d) in
/-- **The square identity everywhere** from the local compatibilities at all `P ≠ P'`. -/
theorem squareIdentity_of_compat (h : ∀ D P P', P ≠ P' → d.SquareCompat D P P') :
    d.SquareIdentity := by
  intro D P P'
  by_cases hP : P = P'
  · subst hP; rfl
  · exact square_of_compat (h D P P' hP) (h D P' P (Ne.symm hP))

variable (d) in
/-- **Existence in Theorem 1 from the local compatibilities**: a system with any prescribed
positive metric on `λ(O)`. -/
theorem exists_system_of_compat (h : ∀ D P P', P ≠ P' → d.SquareCompat D P P') {c : ℝ}
    (hc : 0 < c) : ∃ ν : (X →₀ ℤ) → ℝ, d.IsSystem ν ∧ ν 0 = c :=
  d.exists_system (d.squareIdentity_of_compat h) hc

end InsertionData

end ArithCoh.Theta.LambdaLine
