import RequestProject.Deligne.VecBundleP1Mat
import RequestProject.Deligne.VecBundleChart

/-!
# Rank-`n` chart bundles on a `P1Cover` and their determinant (§9 inputs, B6b)

For a `P1Cover` `C` over a connected base and `G ∈ GL_n(A₀₁)` (`G G' = 1 = G' G`):

* **`P1Cover.vbun G G' h h'`** : `VBun R C.A0 C.A1`, the rank-`n` bundle with charts `A₀ⁿ`,
  `A₁ⁿ`, transition `G` (restrictions `ρ₀`, `G · ρ₁`), and the window model of D4d-1 for the
  vector bundle `π_* E_G` of transition `vbm G` on `ℙ¹_R`. `λ(E_G) = (C.vbun …).lam`.
* **`P1Cover.detUnit G G' h h'`** : the unit `det G ∈ A₀₁ˣ`, and **`P1Cover.detBun`** `= L_{det G}`
  (D3c-1's line bundle `C.L`), the determinant bundle: its charts are the top exterior powers of
  the chart frames of `E_G` and its transition is `det G` (`topWedge_transition`:
  `⋀ⁿ G (e₁ ∧ … ∧ eₙ) = det G · (e₁ ∧ … ∧ eₙ)` on `A₀₁ⁿ`).

General over any `P1Cover` with connected base, any rank `n`.
-/

noncomputable section

open Polynomial LaurentPolynomial Module Matrix TensorProduct

universe u

namespace ArithCoh.Deligne.P1Cover

variable {R : Type u} [CommRing R] (C : P1Cover R) {n : ℕ}

section Wedge

variable {A : Type u} [CommRing A]

/-- **The top exterior power of a frame change is the determinant**: for `G ∈ M_n(A)`,
`⋀ⁿ G (e₁ ∧ … ∧ eₙ) = det G · (e₁ ∧ … ∧ eₙ)` in `⋀ⁿ Aⁿ`. So the determinant bundle of `E_G`
has trivialized charts `⋀ⁿ Aᵢⁿ = Aᵢ (e₁ ∧ … ∧ eₙ)` and transition `det G`, i.e. it is `L_{det G}`. -/
theorem topWedge_transition (G : Matrix (Fin n) (Fin n) A) :
    exteriorPower.ιMulti A n (fun i => G *ᵥ Pi.single i 1) =
      G.det • exteriorPower.ιMulti A n (fun i => (Pi.single i 1 : Fin n → A)) := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff A _).mp fun ℓ => ?_
  have h := congrArg (fun f => f (fun i => G *ᵥ Pi.single i 1))
    ((ℓ.compAlternatingMap (exteriorPower.ιMulti A n)).eq_smul_basis_det (Pi.basisFun A (Fin n)))
  have hb : ⇑(Pi.basisFun A (Fin n)) = fun i => (Pi.single i 1 : Fin n → A) :=
    funext fun i => Pi.basisFun_apply A (Fin n) i
  simp only [LinearMap.compAlternatingMap_apply, AlternatingMap.smul_apply, smul_eq_mul,
    Basis.det_apply, hb] at h
  rw [map_sub, map_smul, h, smul_eq_mul, sub_eq_zero, mul_comm]
  congr 2
  ext i j
  simp [Basis.toMatrix_apply]

end Wedge

section Bun

variable [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
  (G G' : Matrix (Fin n) (Fin n) C.A01) (hGG : G * G' = 1) (hG'G : G' * G = 1)

/-- The window size of the model of `π_* E_G`. -/
abbrev vN : ℕ := bundleN (C.vbm G) (C.vbm' G')

/-- **The rank-`n` chart bundle `E_G` with transition matrix `G`** on the cover, with the window
model (D4d-1) of `π_* E_G` transported along the block coordinates. -/
def vbun : VBun R C.A0 C.A1 :=
  haveI := p1Bundle_model_finite (C.vbm_mul hGG) (C.vbm'_mul hG'G) (bundleN_g (C.vbm G) (C.vbm' G'))
    (bundleN_g' (C.vbm G) (C.vbm' G'))
  haveI := p1Bundle_model_projective (C.vbm_mul hGG) (C.vbm'_mul hG'G)
    (bundleN_g (C.vbm G) (C.vbm' G')) (bundleN_g' (C.vbm G) (C.vbm' G'))
  { rk := n
    E0 := Fin n → C.A0
    E1 := Fin n → C.A1
    E01 := Fin n → C.A01
    r0 := C.vr0
    r1 := C.vr1 G
    P0 := fpP0 (cech2 (iA R (n * C.d)) (rB (C.vbm G))) (fW (R := R) (C.vN G G'))
    P1 := Fin (n * C.d * C.vN G G') → R
    dP := fpD _ _
    u0 := ((C.blockEquiv n C.e0).prodCongr (C.blockEquiv n C.e1)).symm.toLinearMap ∘ₗ fpU0 _ _
    u1 := (C.blockEquiv n C.e01).symm.toLinearMap ∘ₗ fW _
    model := (fp_isQIso _ _ (win_hf _ (C.vbm_mul hGG) (bundleN_g' _ _))).comp
      (isQIso_of_iso ((C.blockEquiv n C.e0).prodCongr (C.blockEquiv n C.e1)).symm
        (C.blockEquiv n C.e01).symm (LinearMap.ext fun x => (C.blockEquiv n C.e01).injective (by
          simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
            cech2_apply, map_sub, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
            vco_r0, vco_r1])))
    p0 := (hasRank_of_preconnected
      (fpP0 (cech2 (iA R (n * C.d)) (rB (C.vbm G))) (fW (R := R) (C.vN G G')))).choose
    p1 := n * C.d * C.vN G G'
    hP0 := (hasRank_of_preconnected _).choose_spec
    hP1 := hasRank_of_basis (Pi.basisFun R _)
    fr0 := LinearEquiv.refl _ _
    fr1 := LinearEquiv.refl _ _ }

theorem vbun_rk : (C.vbun G G' hGG hG'G).rk = n := rfl

end Bun

/-- **`det G` as a unit** of the overlap ring. -/
def detUnit (G G' : Matrix (Fin n) (Fin n) C.A01) (hGG : G * G' = 1) (hG'G : G' * G = 1) :
    C.A01ˣ :=
  ⟨G.det, G'.det, by rw [← det_mul, hGG, det_one], by rw [← det_mul, hG'G, det_one]⟩

/-- **The determinant bundle `det E_G = L_{det G}`.** -/
abbrev detBun [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
    (G G' : Matrix (Fin n) (Fin n) C.A01) (hGG : G * G' = 1) (hG'G : G' * G = 1) :
    CBun R C.A0 C.A1 :=
  C.L (C.detUnit G G' hGG hG'G)

end ArithCoh.Deligne.P1Cover
