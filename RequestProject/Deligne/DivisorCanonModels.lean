import RequestProject.Deligne.DivisorCanonIndep

/-!
# Model independence of the normalized `divisorDetOfModels` (D3d-3b, part 3)

`divW_models` (naturality of `divW` in both models), `divisorDetOfModels_eq_divW`, and
**`divisorDetOfModels_canon`**: `(−1)^{n·deg D}·divisorDetOfModels` commutes with `modelIso` for
every change of the models of `C(M)` and `C(M(−D))`.
-/

noncomputable section

open TensorProduct exteriorPower Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

section TensorAux

variable {R : Type u} [CommRing R] {X X' X'' Y Z W : Type u} [AddCommMonoid X] [Module R X]
  [AddCommMonoid X'] [Module R X'] [AddCommMonoid X''] [Module R X''] [AddCommMonoid Y]
  [Module R Y] [AddCommMonoid Z] [Module R Z] [AddCommMonoid W] [Module R W]

lemma rTensor_congr_trans (m : X ≃ₗ[R] X') (c : Y ≃ₗ[R] Z) (r : Z ≃ₗ[R] W) (y : X ⊗[R] Y) :
    LinearEquiv.rTensor W m (TensorProduct.congr (LinearEquiv.refl R X) (c.trans r) y) =
      TensorProduct.congr (LinearEquiv.refl R X') r (TensorProduct.congr m c y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => rfl

lemma congr_congr_of (m : X ≃ₗ[R] X') (m' : X' ≃ₗ[R] X'') (m'' : X ≃ₗ[R] X'') (c : Y ≃ₗ[R] Z)
    (h : ∀ a, m' (m a) = m'' a) (y : X ⊗[R] Y) :
    TensorProduct.congr m' (LinearEquiv.refl R Z) (TensorProduct.congr m c y) =
      TensorProduct.congr m'' c y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp [h]

end TensorAux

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

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- **`divW` is natural in the models** of `C(M)` and `C(M(−D))` (D1c's `modelIso`). -/
theorem divW_models {P0' P1' Q0' Q1' : Type u} [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1']
    [Module R P1'] [AddCommGroup Q0'] [Module R Q0'] [AddCommGroup Q1'] [Module R Q1']
    [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
    [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
    [Module.Finite R Q0'] [Module.Projective R Q0'] [Module.Finite R Q1'] [Module.Projective R Q1']
    {dQ' : Q0' →ₗ[R] Q1'} {v0' : Q0' →ₗ[R] twist0 (R := R) D (M0 := M0) × M1} {v1' : Q1' →ₗ[R] M01}
    (hT' : IsQIso dQ' (cechTw (R := R) D r0 r1) v0' v1')
    {dP' : P0' →ₗ[R] P1'} {u0' : P0' →ₗ[R] M0 × M1} {u1' : P1' →ₗ[R] M01}
    (hP' : IsQIso dP' (cech2 r0 r1) u0' u1') {p0' p1' q0' q1' : ℕ}
    (hP0' : HasRank (R := R) P0' p0') (hP1' : HasRank (R := R) P1' p1')
    (hQ0' : HasRank (R := R) Q0' q0') (hQ1' : HasRank (R := R) Q1' q1')
    {k : ℕ} (f : (Fin k → R) →ₗ[R] M01) (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c)
    {r : ℕ} [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r) (x : detCx (R := R) P0 P1 p0 p1) :
    TensorProduct.congr (modelIso hT hT' hQ0 hQ1 hQ0' hQ1') (LinearEquiv.refl R _)
        (divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x) =
      divW D r0 r1 hT' hP' hP0' hP1' hQ0' hQ1' hM f hf hr (modelIso hP hP' hP0 hP1 hP0' hP1' x) := by
  haveI := (fp_ses D r0 r1 f hf).finite
  haveI := (fp_ses D r0 r1 f hf).projective
  have hB := (fp_ses D r0 r1 f hf).hasRank hr hM
  have hk : HasRank (R := R) (Fin k → R) (k + 0) := by
    simpa using (hasRank_of_basis (Pi.basisFun R (Fin k)) : HasRank (R := R) (Fin k → R) k)
  have e1 := modelIso_trans hP hP' (fp_isQIso (cech2 r0 r1) f (hfTw D r0 r1 hf)) hP0 hP1 hP0' hP1'
    hB hk x
  simp only [divW, LinearEquiv.trans_apply]
  rw [e1]
  have hk0 : HasRank (R := R) (Fin k → R) k := hasRank_of_basis (Pi.basisFun R _)
  generalize (detSES (fp_ses D r0 r1 f hf) (ses1 (n := k)) hr hM (hasRank_of_basis (Pi.basisFun R _))
    (GDiv.hasRank_punit (R := R))).symm (modelIso hP (fp_isQIso (cech2 r0 r1) f (hfTw D r0 r1 hf))
      hP0 hP1 hB hk x) = y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, modelIso_trans (fp_isQIso _ f hf) hT hT' hr hk0 hQ0 hQ1 hQ0' hQ1' a]

set_option maxHeartbeats 4000000 in
/-- **`divisorDetOfModels` is `divW`** for the window `v₁ ∘ b⁻¹` of the model of `C(M(−D))`,
followed by D4a's `det(M|_D) ≃ det 𝒪_D ⊗ ⟨𝒪(D), M⟩`. -/
theorem divisorDetOfModels_eq_divW {n : ℕ} (b : Basis (Fin n) R Q1)
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) (v1 ∘ₗ b.equivFun.symm.toLinearMap))]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) (v1 ∘ₗ b.equivFun.symm.toLinearMap))]
    (hf : ∀ z, ∃ y c, z = (v1 ∘ₗ b.equivFun.symm.toLinearMap) y - cechTw (R := R) D r0 r1 c)
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) (v1 ∘ₗ b.equivFun.symm.toLinearMap)) q0)
    (x : detCx (R := R) P0 P1 p0 p1) :
    divisorDetOfModels D r0 r1 b hT hP hP0 hP1 hQ0 hQ1 hM x =
      TensorProduct.congr (LinearEquiv.refl R _) (detRestrict D hM)
        (divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM (v1 ∘ₗ b.equivFun.symm.toLinearMap) hf hr x) := by
  delta divisorDetOfModels
  dsimp only
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  delta twoChart_detDivisor detDivisor divW
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  exact rTensor_congr_trans _ _ _ _

omit [Nontrivial R] [Module.Finite R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)]
  [Module.Projective R ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0)] in
include hT in
/-- The model of `C(M(−D))` with `Q¹ = Rⁿ` through a basis (as in `divisorDetOfModels`). -/
lemma isQIso_basis {n : ℕ} (b : Basis (Fin n) R Q1) :
    IsQIso (b.equivFun.toLinearMap ∘ₗ dQ) (cechTw (R := R) D r0 r1)
      (v0 ∘ₗ (LinearEquiv.refl R Q0).toLinearMap) (v1 ∘ₗ b.equivFun.symm.toLinearMap) :=
  (isQIso_of_iso (LinearEquiv.refl R Q0) b.equivFun.symm (LinearMap.ext fun x => by simp)).comp hT

omit [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1] in
set_option maxHeartbeats 4000000 in
/-- **Canonicity of the chart divisor step (D3d-3b).** The normalized step
`(−1)^{n·deg D} · divisorDetOfModels`, with `n` the size of `Q¹` (the window of the model of
`M(−D)`), commutes with D1c's `modelIso` for any change of the models of `C(M)` and `C(M(−D))`:
it is independent of the models. -/
theorem divisorDetOfModels_canon {P0' P1' Q0' Q1' : Type u} [AddCommGroup P0'] [Module R P0']
    [AddCommGroup P1'] [Module R P1'] [AddCommGroup Q0'] [Module R Q0'] [AddCommGroup Q1']
    [Module R Q1']
    [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
    [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
    [Module.Finite R Q0'] [Module.Projective R Q0'] [Module.Finite R Q1'] [Module.Projective R Q1']
    {dQ' : Q0' →ₗ[R] Q1'} {v0' : Q0' →ₗ[R] twist0 (R := R) D (M0 := M0) × M1} {v1' : Q1' →ₗ[R] M01}
    (hT' : IsQIso dQ' (cechTw (R := R) D r0 r1) v0' v1')
    {dP' : P0' →ₗ[R] P1'} {u0' : P0' →ₗ[R] M0 × M1} {u1' : P1' →ₗ[R] M01}
    (hP' : IsQIso dP' (cech2 r0 r1) u0' u1') {p0' p1' q0' q1' : ℕ}
    (hP0' : HasRank (R := R) P0' p0') (hP1' : HasRank (R := R) P1' p1')
    (hQ0' : HasRank (R := R) Q0' q0') (hQ1' : HasRank (R := R) Q1' q1')
    {n n' : ℕ} (b : Basis (Fin n) R Q1) (b' : Basis (Fin n') R Q1')
    (x : detCx (R := R) P0 P1 p0 p1) :
    (-1 : R) ^ (n * D.deg) • TensorProduct.congr (modelIso hT hT' hQ0 hQ1 hQ0' hQ1')
        (LinearEquiv.refl R _) (divisorDetOfModels D r0 r1 b hT hP hP0 hP1 hQ0 hQ1 hM x) =
      (-1 : R) ^ (n' * D.deg) • divisorDetOfModels D r0 r1 b' hT' hP' hP0' hP1' hQ0' hQ1' hM
        (modelIso hP hP' hP0 hP1 hP0' hP1' x) := by
  have hT2 := isQIso_basis D r0 r1 hT b
  have hT2' := isQIso_basis D r0 r1 hT' b'
  haveI := Module.Finite.equiv (fpEquiv hT2)
  haveI := Module.Projective.of_equiv (fpEquiv hT2)
  haveI := Module.Finite.equiv (fpEquiv hT2')
  haveI := Module.Projective.of_equiv (fpEquiv hT2')
  have hf : ∀ z, ∃ y c, z = (v1 ∘ₗ b.equivFun.symm.toLinearMap) y - cechTw (R := R) D r0 r1 c :=
    fun z => by
      obtain ⟨⟨y, c⟩, hyc⟩ := hT2.surj z
      exact ⟨y, c, hyc.symm⟩
  have hf' : ∀ z, ∃ y c, z = (v1' ∘ₗ b'.equivFun.symm.toLinearMap) y - cechTw (R := R) D r0 r1 c :=
    fun z => by
      obtain ⟨⟨y, c⟩, hyc⟩ := hT2'.surj z
      exact ⟨y, c, hyc.symm⟩
  have hr := HasRank.of_equiv (fpEquiv hT2) hQ0
  have hr' := HasRank.of_equiv (fpEquiv hT2') hQ0'
  rw [divisorDetOfModels_eq_divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM b hf hr,
    divisorDetOfModels_eq_divW D r0 r1 hT' hP' hP0' hP1' hQ0' hQ1' hM b' hf' hr']
  have hcomm : ∀ y : detCx (R := R) Q0 Q1 q0 q1 ⊗[R]
      ⋀[R]^D.deg ((A0 ⧸ Ideal.span {D.f}) ⊗[A0] M0),
      TensorProduct.congr (modelIso hT hT' hQ0 hQ1 hQ0' hQ1') (LinearEquiv.refl R _)
        (TensorProduct.congr (LinearEquiv.refl R _) (detRestrict D hM) y) =
      TensorProduct.congr (LinearEquiv.refl R _) (detRestrict D hM)
        (TensorProduct.congr (modelIso hT hT' hQ0 hQ1 hQ0' hQ1') (LinearEquiv.refl R _) y) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  rw [hcomm, divW_models D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM hT' hP' hP0' hP1' hQ0' hQ1' _ hf hr x]
  exact ((map_smul _ _ _).symm.trans (congrArg _ (divW_indep D r0 r1 hT' hP' hP0' hP1' hQ0' hQ1' hM
    _ _ hf hf' hr hr' _))).trans (map_smul _ _ _)

end DivW

end ArithCoh.Deligne
