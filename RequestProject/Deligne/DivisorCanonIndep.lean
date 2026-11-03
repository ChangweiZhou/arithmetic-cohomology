import RequestProject.Deligne.DivisorCanon

/-!
# Window independence of the chart divisor step (D3d-3b, part 2)

`divW_extend'`, `divW_congr_rank`, **`divW_indep`**: `(−1)^{k·deg D} divW f` does not depend on the
window `f` (size `k`).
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

/-- `divW_extend` for a window of any size `k₂ = k + l`. -/
theorem divW_extend' {k k2 l : ℕ} (hk2 : k + l = k2) (f : (Fin k → R) →ₗ[R] M01)
    (f2 : (Fin k2 → R) →ₗ[R] M01)
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c)
    (hf2 : ∀ z, ∃ y c, z = f2 y - cechTw (R := R) D r0 r1 c)
    {e : (Fin k → R) →ₗ[R] (Fin k2 → R)} {p : (Fin k2 → R) →ₗ[R] (Fin l → R)}
    (hep : ShortExact e p) (hfe : f2 ∘ₗ e = f) {r : ℕ}
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r) (x : detCx (R := R) P0 P1 p0 p1) :
    haveI := (ses_jFp _ hfe hep hf).finite
    haveI := (ses_jFp _ hfe hep hf).projective
    divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f2 hf2 ((ses_jFp _ hfe hep hf).hasRank hr
        (hasRank_of_basis (Pi.basisFun R (Fin l)))) x =
      (-1 : R) ^ (l * D.deg) • divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x := by
  subst hk2
  exact divW_extend D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f f2 hf hf2 hep hfe hr x

/-- `divW` does not depend on the rank numeral. -/
theorem divW_congr_rank {k : ℕ} (f : (Fin k → R) →ₗ[R] M01)
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c) {r r' : ℕ}
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r)
    (hr' : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r') (x : detCx (R := R) P0 P1 p0 p1) :
    divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x =
      divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr' x := by
  obtain rfl := HasRank.unique hr hr'
  rfl

set_option maxHeartbeats 4000000 in
/-- **Window independence of the normalized chart divisor step**: for any two windows `f`, `g` of
sizes `k`, `k'`, `(−1)^{k·deg D} divW f = (−1)^{k'·deg D} divW g`. -/
theorem divW_indep {k k' : ℕ} (f : (Fin k → R) →ₗ[R] M01) (g : (Fin k' → R) →ₗ[R] M01)
    (hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) D r0 r1 c)
    (hg : ∀ z, ∃ y c, z = g y - cechTw (R := R) D r0 r1 c) {r r' : ℕ}
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) f)]
    [Module.Finite R (fpP0 (cechTw (R := R) D r0 r1) g)]
    [Module.Projective R (fpP0 (cechTw (R := R) D r0 r1) g)]
    (hr : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) f) r)
    (hr' : HasRank (R := R) (fpP0 (cechTw (R := R) D r0 r1) g) r') (x : detCx (R := R) P0 P1 p0 p1) :
    (-1 : R) ^ (k * D.deg) • divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x =
      (-1 : R) ^ (k' * D.deg) • divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM g hg hr' x := by
  set W : (Fin (k + k') → R) →ₗ[R] M01 :=
    LinearMap.coprod f g ∘ₗ (appL (R := R) k k').symm.toLinearMap
  have hWf : W ∘ₗ ((appL (R := R) k k').toLinearMap ∘ₗ LinearMap.inl R _ _) = f := by
    ext y; simp [W]
  have hWg : W ∘ₗ ((appL (R := R) k k').toLinearMap ∘ₗ LinearMap.inr R _ _) = g := by
    ext y; simp [W]
  have hW : ∀ z, ∃ y c, z = W y - cechTw (R := R) D r0 r1 c := fun z => by
    obtain ⟨y, c, h⟩ := hf z
    exact ⟨_, c, by rw [← hWf] at h; exact h⟩
  have h1 := divW_extend' D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM rfl f W hf hW (ses_appL_inl k k') hWf
    hr x
  have h2 := divW_extend' D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM (Nat.add_comm k' k) g W hg hW
    (ses_appL_inr k k') hWg hr' x
  haveI := (ses_jFp _ hWf (ses_appL_inl k k') hf).finite
  haveI := (ses_jFp _ hWf (ses_appL_inl k k') hf).projective
  rw [divW_congr_rank D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM W hW _
    ((ses_jFp _ hWf (ses_appL_inl k k') hf).hasRank hr
      (hasRank_of_basis (Pi.basisFun R (Fin k'))))] at h2
  rw [h2] at h1
  have hs : ∀ m : ℕ, (-1 : R) ^ m * (-1 : R) ^ m = 1 := fun m => by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : R) ^ (k * D.deg) • divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x
      = (-1 : R) ^ (k * D.deg) • ((-1 : R) ^ (k' * D.deg) • ((-1 : R) ^ (k' * D.deg) •
          divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM f hf hr x)) := by
        rw [smul_smul ((-1 : R) ^ (k' * D.deg)), hs, one_smul]
    _ = (-1 : R) ^ (k * D.deg) • ((-1 : R) ^ (k' * D.deg) • ((-1 : R) ^ (k * D.deg) •
          divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM g hg hr' x)) := by rw [← h1]
    _ = (-1 : R) ^ (k' * D.deg) • divW D r0 r1 hT hP hP0 hP1 hQ0 hQ1 hM g hg hr' x := by
        rw [smul_comm ((-1 : R) ^ (k' * D.deg)), smul_smul, hs, one_smul]

end DivW

end ArithCoh.Deligne
