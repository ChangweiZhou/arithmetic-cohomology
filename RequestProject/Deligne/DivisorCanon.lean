import RequestProject.Deligne.StepCanon

/-!
# Canonicity of the chart divisor step `divisorDetOfModels` (D3d-3b)

D4c-4's `divisorDetOfModels` (and D4b-1's `twoChart_detDivisor`) compute (7.2.1) for `𝒪(D)` from
fibre-product models whose window is the model `Q` of `M(−D)`. As for `GDiv.step` (D3d-2a), it
depends on that window through a sign. This file proves:

* `divW`: the chart divisor step with an arbitrary window; `divisorDetOfModels_eq_divW`;
* `divW_extend`: extending the window by `l` columns multiplies it by `(−1)^{l·deg D}`;
* `divW_indep`: `(−1)^{k·deg D} divW f` does not depend on the window `f` (size `k`);
* `divW_models`: `divW` is natural in the models of `C(M)` and `C(M(−D))`;
* **`divisorDetOfModels_canon`**: the normalized step `(−1)^{n·deg D}·divisorDetOfModels`
  (`n = rank Q¹`) commutes with `modelIso` for every change of both models, so it is
  model-independent.

The proofs follow D3d-2a's `stepW_extend`/`stepW_indep` with the divisor sequence `fp_ses`.
This file holds `divW` and `divW_extend`; `DivisorCanonIndep.lean` holds `divW_indep`, and
`DivisorCanonModels.lean` holds `divW_models`, `divisorDetOfModels_eq_divW` and
`divisorDetOfModels_canon`.
-/

noncomputable section

open TensorProduct exteriorPower Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

section DivW

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 : Type u} [CommRing A0] [Algebra R A0]
  (D : EffDiv R A0)
  {M0 M1 M01 : Type u} [AddCommGroup M0] [Module A0 M0] [Module R M0] [IsScalarTower R A0 M0]
  [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01]
  (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01)
  {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  {dQ : Q0 →ₗ[R] Q1} {v0 : Q0 →ₗ[R] twist0 (R := R) D (M0 := M0) × M1} {v1 : Q1 →ₗ[R] M01}
  (hT : IsQIso dQ (cechTw (R := R) D r0 r1) v0 v1)
  {dP : P0 →ₗ[R] P1} {u0 : P0 →ₗ[R] M0 × M1} {u1 : P1 →ₗ[R] M01}
  (hP : IsQIso dP (cech2 r0 r1) u0 u1) {p0 p1 q0 q1 : ℕ}
  (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
  (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
  (hM : HasRank (R := R) ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0) D.deg)

omit [Nontrivial R] [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)] in
lemma hfTw {k : ℕ} {f : (Fin k → R) →ₗ[R] M01}
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c) :
    ∀ z, ∃ y c, z = f y - cech2 r0 r1 c := fun z => by
  obtain ⟨y, c, hc⟩ := hf z
  exact ⟨y, incl0 (R := R) D c, hc⟩

include hM in
/-- **The chart divisor step with an arbitrary window `f`** for the model of `M(−D)`:
`det P ≃ det Q ⊗ det(M|_D)`. -/
def divW {k : ℕ} (f : (Fin k → R) →ₗ[R] M01)
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r) :
    detCx (R := R) P0 P1 p0 p1 ≃ₗ[R]
      detCx (R := R) Q0 Q1 q0 q1 ⊗[R] ⋀[R]^D.deg ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0) :=
  haveI := (fp_ses D r0 r1 f hf).finite
  haveI := (fp_ses D r0 r1 f hf).projective
  (modelIso hP (fp_isQIso (cech2 r0 r1) f (hfTw D r0 r1 hf)) hP0 hP1
      ((fp_ses D r0 r1 f hf).hasRank hr hM)
      (by simpa using (hasRank_of_basis (Pi.basisFun R (Fin k)) : HasRank (R := R) (Fin k → R) k))).trans
    ((detSES (fp_ses D r0 r1 f hf) (ses1 (n := k)) hr hM (hasRank_of_basis (Pi.basisFun R _))
        (GDiv.hasRank_punit (R := R))).symm.trans
      (TensorProduct.congr (modelIso (fp_isQIso _ _ hf) hT hr
        (hasRank_of_basis (Pi.basisFun R _)) hQ0 hQ1) detConc0))

set_option maxHeartbeats 4000000 in
/-- The inverse of `divW` on pure tensors. -/
theorem divW_symm_tmul {k : ℕ} (f : (Fin k → R) →ₗ[R] M01)
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r)
    (φ : detCx (R := R) Q0 Q1 q0 q1) (ν : ⋀[R]^D.deg ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)) :
    haveI := (fp_ses D r0 r1 f hf).finite
    haveI := (fp_ses D r0 r1 f hf).projective
    (divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr).symm (φ ⊗ₜ ν) =
      modelIso (fp_isQIso (cech2 r0 r1) f (hfTw D r0 r1 hf)) hP
        ((fp_ses D r0 r1 f hf).hasRank hr hM)
        (by simpa using (hasRank_of_basis (Pi.basisFun R (Fin k)) : HasRank (R := R) (Fin k → R) k))
        hP0 hP1
        (detSES (fp_ses D r0 r1 f hf) (ses1 (n := k)) hr hM (hasRank_of_basis (Pi.basisFun R _))
          (GDiv.hasRank_punit (R := R))
          (modelIso hT (fp_isQIso _ _ hf) hQ0 hQ1 hr (hasRank_of_basis (Pi.basisFun R _)) φ ⊗ₜ
            detConc0.symm ν)) := by
  simp only [divW, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    TensorProduct.congr_symm_tmul, LinearEquiv.symm_symm]
  erw [modelIso_symm_apply, modelIso_symm_apply]

set_option maxHeartbeats 16000000 in
/-- **Extending the window by `l` columns changes the chart divisor step by `(−1)^{l·deg D}`.** -/
theorem divW_extend {k l : ℕ} (f : (Fin k → R) →ₗ[R] M01) (f2 : (Fin (k + l) → R) →ₗ[R] M01)
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c)
    (hf2 : ∀ z, ∃ y c, z = f2 y - cechTw (R := R) D r0 r1 c)
    {e : (Fin k → R) →ₗ[R] (Fin (k + l) → R)} {p : (Fin (k + l) → R) →ₗ[R] (Fin l → R)}
    (hep : ShortExact e p) (hfe : f2 ∘ₗ e = f) {r : ℕ}
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r) (x : detCx (R := R) P0 P1 p0 p1) :
    haveI := (ses_jFp _ hfe hep hf).finite
    haveI := (ses_jFp _ hfe hep hf).projective
    divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f2 hf2 ((ses_jFp _ hfe hep hf).hasRank hr
        (hasRank_of_basis (Pi.basisFun R (Fin l)))) x =
      (-1 : R) ^ (l * D.deg) • divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x := by
  have AB0 := ses_jFp (cechTw (R := R) D r0 r1) hfe hep hf
  haveI := AB0.finite
  haveI := AB0.projective
  have CD0 := ses_jFp (cech2 r0 r1) hfe hep (hfTw D r0 r1 hf)
  have AC0 := fp_ses D r0 r1 f hf
  have BD0 := fp_ses D r0 r1 f2 hf2
  haveI := AC0.finite
  haveI := AC0.projective
  haveI := BD0.finite
  haveI := BD0.projective
  have hk : HasRank (R := R) (Fin k → R) k := hasRank_of_basis (Pi.basisFun R _)
  have hl : HasRank (R := R) (Fin l → R) l := hasRank_of_basis (Pi.basisFun R _)
  have hkl : HasRank (R := R) (Fin (k + l) → R) (k + l) := hasRank_of_basis (Pi.basisFun R _)
  have h0 := GDiv.hasRank_punit (R := R)
  set c : R := (-1 : R) ^ (l * D.deg)
  have hc : c * c = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  set S1 := divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr
  set S2 := divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f2 hf2 (AB0.hasRank hr hl)
  suffices hsymm : ∀ y, S2.symm y = c • S1.symm y by
    have h1 := hsymm (S1 x)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_eq] at h1
    rw [h1, map_smul, smul_smul, hc, one_smul]
  intro y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, hy, hz, smul_add]
  | tmul φ ν =>
    rw [divW_symm_tmul, divW_symm_tmul]
    -- the window inclusion on `C(M(−D))`
    rw [← modelIso_trans hT (fp_isQIso _ _ hf) (fp_isQIso _ _ hf2) hQ0 hQ1 hr hk
      (AB0.hasRank hr hl) hkl,
      modelIso_eq _ _ (isLift_jFp (cechTw (R := R) D r0 r1) hfe),
      detQ_acyclic' AB0 hep (LinearEquiv.refl R _) rfl rfl hr hk hl hl _ _ _ rfl rfl, detSES'_rfl]
    -- the window inclusion on `C(M)`
    rw [← modelIso_trans (fp_isQIso _ _ (hfTw D r0 r1 hf)) (fp_isQIso _ _ (hfTw D r0 r1 hf2)) hP
      (AC0.hasRank hr hM) (by simpa using hk) (BD0.hasRank (AB0.hasRank hr hl) hM)
      (by simpa using hkl) hP0 hP1,
      modelIso_eq _ _ (isLift_jFp (cech2 r0 r1) hfe),
      detQ_acyclic' CD0 hep (LinearEquiv.refl R _) rfl rfl (AC0.hasRank hr hM) (by simpa using hk)
        hl hl _ _ _ (by omega) (by omega)]
    refine Eq.trans (congrArg _ ?_) (LinearEquiv.map_smul _ c _)
    have := detSES_twoFilt AB0 hep AC0 (ses1 (n := k)) BD0 (ses1 (n := k + l)) CD0 hep
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      hr hk hl hl hM h0 rfl rfl (by omega) (by omega)
      (modelIso hT (fp_isQIso _ _ hf) hQ0 hQ1 hr hk φ)
      (map l (LinearEquiv.refl R (Fin l → R)).symm.toLinearMap) (detConc0.symm ν)
    rw [detSES'_rfl] at this
    rw [this]
    simp [c]

end DivW

end ArithCoh.Deligne
