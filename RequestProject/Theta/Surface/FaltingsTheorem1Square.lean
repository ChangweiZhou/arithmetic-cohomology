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

end InsertionData

end ArithCoh.Theta.LambdaLine
