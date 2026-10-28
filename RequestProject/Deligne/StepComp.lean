import RequestProject.Deligne.StepCanon

/-!
# Composition of divisor steps (D3d-2b)

* `detSES_assoc`: associativity of `detSES` for a two-step filtration of two-term complexes
  (from D1a's `detMul_assoc` in each degree). Flexible rank numerals are handled by `castDet`.
* `detConc0_detSES`: `det` of a short exact sequence of modules, as complexes in degree `0`.
* `stepW_comp`: for `B ⊂ B' ⊂ B''` with steps `G₁`, `G₂` and a step `G` for the composite
  (`ι_G = ι₂ ι₁`, compatible `0 → V₁ → V → V₂ → 0`), the step of `G` is the composite of the
  steps of `G₁` and `G₂`, all computed with the window of `B` pushed forward.
* **`stepN_comp`**: the same for the normalized (model-independent) steps of D3d-2a, with no
  sign: `stepN_G⁻¹(φ ⊗ (ν₁ ∧ ν₂)) = stepN_{G₂}⁻¹(stepN_{G₁}⁻¹(φ ⊗ ν₁) ⊗ ν₂)`.
-/

noncomputable section

open TensorProduct exteriorPower Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

/-! ### Associativity of `detSES` for a two-step filtration of complexes -/

section Assoc3

variable {R : Type u} [CommRing R] [Nontrivial R]
  {A0 B0 C0 D0 E0 F0 A1 B1 C1 D1 E1 F1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup B0] [Module R B0] [AddCommGroup C0] [Module R C0]
  [AddCommGroup D0] [Module R D0] [AddCommGroup E0] [Module R E0] [AddCommGroup F0] [Module R F0]
  [AddCommGroup A1] [Module R A1] [AddCommGroup B1] [Module R B1] [AddCommGroup C1] [Module R C1]
  [AddCommGroup D1] [Module R D1] [AddCommGroup E1] [Module R E1] [AddCommGroup F1] [Module R F1]
  [Module.Finite R A0] [Module.Projective R A0] [Module.Finite R C0] [Module.Projective R C0]
  [Module.Finite R E0] [Module.Projective R E0]
  [Module.Finite R A1] [Module.Projective R A1] [Module.Finite R C1] [Module.Projective R C1]
  [Module.Finite R E1] [Module.Projective R E1]
  [Module.Finite R B0] [Module.Projective R B0] [Module.Finite R F0] [Module.Projective R F0]
  [Module.Finite R B1] [Module.Projective R B1] [Module.Finite R F1] [Module.Projective R F1]
  {iA0 : A0 →ₗ[R] B0} {pC0 : B0 →ₗ[R] C0} {jB0 : B0 →ₗ[R] D0} {pF0 : D0 →ₗ[R] F0}
  {iC0 : C0 →ₗ[R] F0} {pE0 : F0 →ₗ[R] E0}
  {iA1 : A1 →ₗ[R] B1} {pC1 : B1 →ₗ[R] C1} {jB1 : B1 →ₗ[R] D1} {pF1 : D1 →ₗ[R] F1}
  {iC1 : C1 →ₗ[R] F1} {pE1 : F1 →ₗ[R] E1}
  (AB0 : ShortExact iA0 pC0) (AB1 : ShortExact iA1 pC1)
  (AD0 : ShortExact (jB0 ∘ₗ iA0) pF0) (AD1 : ShortExact (jB1 ∘ₗ iA1) pF1)
  (CF0 : ShortExact iC0 pE0) (CF1 : ShortExact iC1 pE1)
  (BD0 : ShortExact jB0 (pE0 ∘ₗ pF0)) (BD1 : ShortExact jB1 (pE1 ∘ₗ pF1))
  (hc0 : pF0 ∘ₗ jB0 = iC0 ∘ₗ pC0) (hc1 : pF1 ∘ₗ jB1 = iC1 ∘ₗ pC1)
  {a0 a1 c0 c1 e0 e1 : ℕ} (hA0 : HasRank (R := R) A0 a0) (hA1 : HasRank (R := R) A1 a1)
  (hC0 : HasRank (R := R) C0 c0) (hC1 : HasRank (R := R) C1 c1)
  (hE0 : HasRank (R := R) E0 e0) (hE1 : HasRank (R := R) E1 e1)

include hc0 hc1 in
set_option maxHeartbeats 4000000 in
/-- **Associativity of `detSES`** for `A ⊂ B ⊂ D` with `C = B/A`, `F = D/A`, `E = D/B = F/C`:
`det A ⊗ det F ≃ det D` (with `det F = det C ⊗ det E`) agrees with
`det A ⊗ det C ≃ det B`, then `det B ⊗ det E ≃ det D`. -/
theorem detSES_assoc {n0 n1 : ℕ} (f0 : a0 + (c0 + e0) = n0) (f1 : a1 + (c1 + e1) = n1)
    (f0' : a0 + c0 + e0 = n0) (f1' : a1 + c1 + e1 = n1)
    (x : detCx (R := R) A0 A1 a0 a1) (γ : detCx (R := R) C0 C1 c0 c1)
    (ε : detCx (R := R) E0 E1 e0 e1) :
    detSES' AD0 AD1 hA0 (CF0.hasRank hC0 hE0) hA1 (CF1.hasRank hC1 hE1) f0 f1
        (x ⊗ₜ detSES CF0 CF1 hC0 hE0 hC1 hE1 (γ ⊗ₜ ε)) =
      detSES' BD0 BD1 (AB0.hasRank hA0 hC0) hE0 (AB1.hasRank hA1 hC1) hE1 f0' f1'
        (detSES AB0 AB1 hA0 hC0 hA1 hC1 (x ⊗ₜ γ) ⊗ₜ ε) := by
  subst f0' f1'
  have hB1 := AB1.hasRank hA1 hC1
  have hF1 := CF1.hasRank hC1 hE1
  refine LinearMap.ext fun δ => ?_
  obtain ⟨t, rfl⟩ := (detMulEquiv BD1 hB1 hE1).surjective δ
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add] at hy hz ⊢; rw [hy, hz]
  | tmul β ε1 =>
    obtain ⟨s, rfl⟩ := (detMulEquiv AB1 hA1 hC1).surjective β
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [map_add, add_tmul] at hy hz ⊢; rw [hy, hz]
    | tmul α1 γ1 =>
      have hδ : castExt f1.symm (detMulEquiv BD1 hB1 hE1 (detMulEquiv AB1 hA1 hC1 (α1 ⊗ₜ γ1) ⊗ₜ ε1))
          = detMulEquiv AD1 hA1 hF1 (α1 ⊗ₜ detMulEquiv CF1 hC1 hE1 (γ1 ⊗ₜ ε1)) := by
        apply Subtype.ext
        rw [castExt_coe]
        exact (detMul_assoc iA1 pC1 jB1 pF1 iC1 pE1 AB1 AD1.exact BD1.exact hc1 hA1 hC1
          AB1.sec AB1.sec_spec AD1.sec AD1.sec_spec CF1.sec CF1.sec_spec BD1.sec BD1.sec_spec
          α1 γ1 ε1).symm
      rw [detSES'_rfl, detSES'_apply, hδ, detSES_tmul, detSES_tmul, detSES_tmul, detSES_tmul]
      apply Subtype.ext
      rw [castExt_coe]
      exact detMul_assoc iA0 pC0 jB0 pF0 iC0 pE0 AB0 AD0.exact BD0.exact hc0 hA0 hC0
          AB0.sec AB0.sec_spec AD0.sec AD0.sec_spec CF0.sec CF0.sec_spec BD0.sec BD0.sec_spec
          (x α1) (γ γ1) (ε ε1)

end Assoc3


/-! ### Casts of rank numerals -/

section Cast

variable {R : Type u} [CommRing R] {P0 P1 : Type u} [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]

/-- Change of the rank numerals of `detCx`. -/
def castDet {p0 p0' p1 p1' : ℕ} (e0 : p0 = p0') (e1 : p1 = p1') :
    detCx (R := R) P0 P1 p0 p1 ≃ₗ[R] detCx (R := R) P0 P1 p0' p1' := by
  subst e0 e1; exact LinearEquiv.refl R _

variable [Nontrivial R]

lemma detSES'_eq {P0' P1' P0'' P1'' : Type u} [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1']
    [Module R P1'] [AddCommGroup P0''] [Module R P0''] [AddCommGroup P1''] [Module R P1'']
    [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
    [Module.Finite R P0''] [Module.Projective R P0''] [Module.Finite R P1'']
    [Module.Projective R P1'']
    {i0 : P0' →ₗ[R] P0} {π0 : P0 →ₗ[R] P0''} {i1 : P1' →ₗ[R] P1} {π1 : P1 →ₗ[R] P1''}
    {a0 c0 a1 c1 : ℕ} (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1) {n0 n1 : ℕ}
    (e0 : a0 + c0 = n0) (e1 : a1 + c1 = n1) (x) :
    detSES' h0 h1 hA0 hC0 hA1 hC1 e0 e1 x = castDet e0 e1 (detSES h0 h1 hA0 hC0 hA1 hC1 x) := by
  subst e0 e1; rfl

lemma detSES_congr {P0' P1' P0'' P1'' : Type u} [AddCommGroup P0'] [Module R P0']
    [AddCommGroup P1'] [Module R P1'] [AddCommGroup P0''] [Module R P0''] [AddCommGroup P1'']
    [Module R P1''] [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1']
    [Module.Projective R P1'] [Module.Finite R P0''] [Module.Projective R P0'']
    [Module.Finite R P1''] [Module.Projective R P1'']
    {i0 i0' : P0' →ₗ[R] P0} {π0 π0' : P0 →ₗ[R] P0''} {i1 i1' : P1' →ₗ[R] P1}
    {π1 π1' : P1 →ₗ[R] P1''} {a0 c0 a1 c1 : ℕ} (hi0 : i0 = i0') (hp0 : π0 = π0') (hi1 : i1 = i1')
    (hp1 : π1 = π1') (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1) (h0' : ShortExact i0' π0')
    (h1' : ShortExact i1' π1')
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1) :
    detSES h0 h1 hA0 hC0 hA1 hC1 = detSES h0' h1' hA0 hC0 hA1 hC1 := by
  subst hi0 hp0 hi1 hp1; rfl

lemma modelIso_castDet {Q0 Q1 C0 C1 : Type u} [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1]
    [Module R Q1] [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    {_ : Module.Finite R P0} {_ : Module.Projective R P0} {_ : Module.Finite R P1}
    {_ : Module.Projective R P1} {_ : Module.Finite R Q0} {_ : Module.Projective R Q0}
    {_ : Module.Finite R Q1} {_ : Module.Projective R Q1}
    {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0}
    {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1}
    (hu : IsQIso d dC u0 u1) (hv : IsQIso d' dC v0 v1) {p0 p0' p1 p1' q0 q1 : ℕ}
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (hP0' : HasRank (R := R) P0 p0') (hP1' : HasRank (R := R) P1 p1')
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) (e0 : p0 = p0') (e1 : p1 = p1')
    (x : detCx (R := R) P0 P1 p0 p1) :
    modelIso hu hv hP0' hP1' hQ0 hQ1 (castDet e0 e1 x) = modelIso hu hv hP0 hP1 hQ0 hQ1 x := by
  subst e0 e1; rfl

lemma modelIso_self' {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1]
    [Module R C1] {_ : Module.Finite R P0} {_ : Module.Projective R P0} {_ : Module.Finite R P1}
    {_ : Module.Projective R P1} {d : P0 →ₗ[R] P1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0}
    {u1 : P1 →ₗ[R] C1} (hu : IsQIso d dC u0 u1) {p0 p1 q0 q1 : ℕ}
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1)
    (hQ0 : HasRank (R := R) P0 q0) (hQ1 : HasRank (R := R) P1 q1) (e0 : p0 = q0) (e1 : p1 = q1)
    (x : detCx (R := R) P0 P1 p0 p1) :
    modelIso hu hu hP0 hP1 hQ0 hQ1 x = castDet e0 e1 x := by
  subst e0 e1; exact modelIso_self hu hP0 hP1 x

lemma detSES_castDet {P0' P1' P0'' P1'' : Type u} [AddCommGroup P0'] [Module R P0']
    [AddCommGroup P1'] [Module R P1'] [AddCommGroup P0''] [Module R P0''] [AddCommGroup P1'']
    [Module R P1''] [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1']
    [Module.Projective R P1'] [Module.Finite R P0''] [Module.Projective R P0'']
    [Module.Finite R P1''] [Module.Projective R P1'']
    {i0 : P0' →ₗ[R] P0} {π0 : P0 →ₗ[R] P0''} {i1 : P1' →ₗ[R] P1} {π1 : P1 →ₗ[R] P1''}
    {a0 a0' c0 a1 a1' c1 : ℕ} (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hA0 : HasRank (R := R) P0' a0) (hA0' : HasRank (R := R) P0' a0')
    (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hA1' : HasRank (R := R) P1' a1')
    (hC1 : HasRank (R := R) P1'' c1) (e0 : a0 = a0') (e1 : a1 = a1') (x) (y) :
    detSES h0 h1 hA0' hC0 hA1' hC1 (castDet e0 e1 x ⊗ₜ y) =
      castDet (by omega) (by omega) (detSES h0 h1 hA0 hC0 hA1 hC1 (x ⊗ₜ y)) := by
  subst e0 e1; rfl

end Cast

/-! ### `det` of a short exact sequence of modules, as complexes concentrated in degree `0` -/

section Conc

variable {R : Type u} [CommRing R] [Nontrivial R] {V1 V V2 : Type u} [AddCommGroup V1] [Module R V1]
  [AddCommGroup V] [Module R V] [AddCommGroup V2] [Module R V2] [Module.Finite R V1]
  [Module.Projective R V1] [Module.Finite R V2] [Module.Projective R V2]
  {j : V1 →ₗ[R] V} {q : V →ₗ[R] V2} (hjq : ShortExact j q) {v1 v2 : ℕ}
  (hV1 : HasRank (R := R) V1 v1) (hV2 : HasRank (R := R) V2 v2)

lemma ses_punit : ShortExact (0 : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1}) (0 : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1}) where
  inj x y _ := Subsingleton.elim x y
  exact x := by simp only [LinearMap.zero_apply, true_iff]; exact ⟨0, Subsingleton.elim _ _⟩
  surj x := ⟨0, Subsingleton.elim _ _⟩

include hjq in
lemma detConc0_detSES (ν1 : ⋀[R]^v1 V1) (ν2 : ⋀[R]^v2 V2) :
    detConc0.symm (detMulEquiv hjq hV1 hV2 (ν1 ⊗ₜ ν2)) =
      detSES hjq ses_punit hV1 hV2 (GDiv.hasRank_punit (R := R)) (GDiv.hasRank_punit (R := R))
        (detConc0.symm ν1 ⊗ₜ detConc0.symm ν2) := by
  rw [LinearEquiv.symm_apply_eq]
  set u : ⋀[R]^0 PUnit.{u + 1} := (exteriorPower.zeroEquiv R PUnit.{u + 1}).symm 1
  have hu : u = exteriorPower.ιMulti R 0 Fin.elim0 := by
    rw [LinearEquiv.symm_apply_eq, exteriorPower.zeroEquiv_ιMulti]
  have hc : ∀ {W : Type u} [AddCommGroup W] [Module R W] {w : ℕ} (φ : detCx (R := R) W PUnit w 0),
      detConc0 φ = φ u := fun φ => rfl
  have hu2 : u = detMulEquiv (ses_punit (R := R)) (GDiv.hasRank_punit (R := R))
      (GDiv.hasRank_punit (R := R)) (u ⊗ₜ u) := by
    apply Subtype.ext
    rw [detMulEquiv_tmul, wedge_coe, hu, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti, ιMulti_apply_coe, ιMulti_apply_coe, ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_zero_apply, ExteriorAlgebra.ιMulti_zero_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
  rw [hc, hu2]
  erw [detSES_tmul]
  congr 1
  rw [← hc, ← hc, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Conc


/-! ### Composition of divisor steps -/

namespace GDiv

variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B B' B'' : CBun R A0 A1}

/-- `G` with its inclusions replaced by the (equal) composites `ι₂ ι₁`. -/
abbrev reι (G1 : GDiv B B') (G2 : GDiv B' B'') (G : GDiv B B'')
    (hι0 : G.ι0 = G2.ι0 ∘ₗ G1.ι0) (hι1 : G.ι1 = G2.ι1 ∘ₗ G1.ι1) : GDiv B B'' where
  K0 := G.K0
  K1 := G.K1
  ι0 := G2.ι0 ∘ₗ G1.ι0
  ι1 := G2.ι1 ∘ₗ G1.ι1
  π0 := G.π0
  π1 := G.π1
  dK := G.dK
  hι := hι0 ▸ hι1 ▸ G.hι
  hπ := G.hπ
  inj0 := hι0 ▸ G.inj0
  inj1 := hι1 ▸ G.inj1
  ex0 := hι0 ▸ G.ex0
  ex1 := hι1 ▸ G.ex1
  surj0 := G.surj0
  h1 := G.h1

lemma reι_eq (G1 : GDiv B B') (G2 : GDiv B' B'') (G : GDiv B B'')
    (hι0 : G.ι0 = G2.ι0 ∘ₗ G1.ι0) (hι1 : G.ι1 = G2.ι1 ∘ₗ G1.ι1) : reι G1 G2 G hι0 hι1 = G := by
  obtain ⟨K0, K1, ι0, ι1, π0, π1, dK, hιG, hπG, inj0, inj1, ex0, ex1, surj0, h1G⟩ := G
  cases hι0
  cases hι1
  rfl

end GDiv



namespace GDiv

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B B' B'' : CBun R A0 A1}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 16000000 in
/-- **Composition of divisor steps**: for `B ⊂ B' ⊂ B''` (steps `G₁`, `G₂`, and `G` for the
composite, `ι_G = ι₂ ι₁`) with `0 → V₁ → V → V₂ → 0` compatible with the projections, the step
of `G` with `det V = det V₁ ⊗ det V₂` is the composite of the steps of `G₁` and `G₂` (all
computed with the window of `B`, pushed forward). Stated for `reι G₁ G₂ G` (`= G`, `reι_eq`). -/
theorem stepW_comp (G1 : GDiv B B') (G2 : GDiv B' B'') (G : GDiv B B'')
    (hι0 : G.ι0 = G2.ι0 ∘ₗ G1.ι0) (hι1 : G.ι1 = G2.ι1 ∘ₗ G1.ι1)
    [Module.Finite R G1.V] [Module.Projective R G1.V] [Module.Finite R G2.V]
    [Module.Projective R G2.V] [Module.Finite R G.V] [Module.Projective R G.V]
    (j : G1.V →ₗ[R] G.V) (q : G.V →ₗ[R] G2.V) (hjq : ShortExact j q)
    (κ0 : G1.K0 →ₗ[R] G.K0) (hκ : κ0 ∘ₗ G1.π0 = G.π0 ∘ₗ G2.ι0) (hj : ∀ x, (j x).1 = κ0 x.1)
    (μ0 : G.K0 →ₗ[R] G2.K0) (hμ : μ0 ∘ₗ G.π0 = G2.π0) (hq : ∀ x, (q x).1 = μ0 x.1)
    {v1 v2 : ℕ} (hV1 : HasRank (R := R) G1.V v1) (hV2 : HasRank (R := R) G2.V v2)
    {k : ℕ} (f : (Fin k → R) →ₗ[R] B.M01) (hf : ∀ z, ∃ y c, z = f y - cech2 B.r0 B.r1 c)
    {r : ℕ} [Module.Finite R (fpP0 (cech2 B.r0 B.r1) f)]
    [Module.Projective R (fpP0 (cech2 B.r0 B.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B.r0 B.r1) f) r)
    (φ : B.lam) (ν1 : ⋀[R]^v1 G1.V) (ν2 : ⋀[R]^v2 G2.V) :
    haveI := (G1.m_sesW f hf).finite
    haveI := (G1.m_sesW f hf).projective
    ((reι G1 G2 G hι0 hι1).stepW (hjq.hasRank hV1 hV2) f hf hr).symm
        (φ ⊗ₜ detMulEquiv hjq hV1 hV2 (ν1 ⊗ₜ ν2)) =
      (G2.stepW hV2 (G1.ι1 ∘ₗ f) (G1.hfW f hf) ((G1.m_sesW f hf).hasRank hr hV1)).symm
        ((G1.stepW hV1 f hf hr).symm (φ ⊗ₜ ν1) ⊗ₜ ν2) := by
  set G' := reι G1 G2 G hι0 hι1
  have hk : HasRank (R := R) (Fin k → R) k := hasRank_of_basis (Pi.basisFun R _)
  have h0 := hasRank_punit (R := R)
  have AB0 := G1.m_sesW f hf
  haveI := AB0.finite
  haveI := AB0.projective
  have hfB' := G1.hfW f hf
  have BD0' := G2.m_sesW (G1.ι1 ∘ₗ f) hfB'
  have AD0' := G'.m_sesW f hf
  have hEq : G'.mInclW f = G2.mInclW (G1.ι1 ∘ₗ f) ∘ₗ G1.mInclW f :=
    LinearMap.ext fun x => Subtype.ext rfl
  have hEq2 : G2.mProjW (G1.ι1 ∘ₗ f) = q ∘ₗ G'.mProjW f := LinearMap.ext fun x => Subtype.ext (by
    rw [LinearMap.comp_apply, hq]
    show G2.π0 x.1.2 = μ0 (G.π0 x.1.2)
    rw [← hμ]; rfl)
  have AD0 : ShortExact (G2.mInclW (G1.ι1 ∘ₗ f) ∘ₗ G1.mInclW f) (G'.mProjW f) := hEq ▸ AD0'
  have BD0 : ShortExact (G2.mInclW (G1.ι1 ∘ₗ f)) (q ∘ₗ G'.mProjW f) := hEq2 ▸ BD0'
  have AD1 : ShortExact ((LinearMap.id : (Fin k → R) →ₗ[R] (Fin k → R)) ∘ₗ LinearMap.id)
      (0 : (Fin k → R) →ₗ[R] PUnit.{u + 1}) := by simpa using (ses1 (R := R) (n := k))
  have BD1 : ShortExact (LinearMap.id : (Fin k → R) →ₗ[R] (Fin k → R))
      ((0 : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1}) ∘ₗ (0 : (Fin k → R) →ₗ[R] PUnit.{u + 1})) := by
    simpa using (ses1 (R := R) (n := k))
  have hc0 : G'.mProjW f ∘ₗ G2.mInclW (G1.ι1 ∘ₗ f) = j ∘ₗ G1.mProjW f :=
    LinearMap.ext fun x => Subtype.ext (by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hj]
      show G.π0 (G2.ι0 x.1.2) = κ0 (G1.π0 x.1.2)
      rw [← LinearMap.comp_apply κ0, hκ]; rfl)
  have hc1 : (0 : (Fin k → R) →ₗ[R] PUnit.{u + 1}) ∘ₗ LinearMap.id =
      (0 : PUnit.{u + 1} →ₗ[R] PUnit.{u + 1}) ∘ₗ (0 : (Fin k → R) →ₗ[R] PUnit.{u + 1}) :=
    LinearMap.ext fun _ => Subsingleton.elim _ _
  rw [stepW_symm_tmul, stepW_symm_tmul, stepW_symm_tmul, modelIso_trans,
    modelIso_self' _ _ _ _ _ rfl (by omega), detConc0_detSES hjq hV1 hV2]
  have key := detSES_assoc AB0 (ses1 (n := k)) AD0 AD1 hjq ses_punit BD0 BD1 hc0 hc1 hr hk hV1 h0
    hV2 h0 (n0 := r + v1 + v2) (n1 := k + 0 + 0) (by omega) (by omega) rfl rfl
    (modelIso B.model (fp_isQIso _ _ hf) B.hP0 (hasRank_of_basis (Pi.basisFun R _)) hr hk φ)
    (detConc0.symm ν1) (detConc0.symm ν2)
  rw [detSES'_rfl, detSES'_eq] at key
  rw [detSES_congr hEq.symm rfl (LinearMap.id_comp _) rfl AD0 AD1 AD0' (ses1 (n := k))] at key
  rw [detSES_congr rfl hEq2.symm rfl (LinearMap.zero_comp _) BD0 BD1 BD0' (ses1 (n := k))] at key
  have hk0 : HasRank (R := R) (Fin k → R) (k + 0) := by simpa using hk
  rw [detSES_castDet BD0' (ses1 (n := k)) (AB0.hasRank hr hV1) _ hV2 hk0 _ h0 rfl (by omega),
    modelIso_castDet (hP0 := BD0'.hasRank (AB0.hasRank hr hV1) hV2)
      (hP1 := (by simpa using hk : HasRank (R := R) (Fin k → R) (k + 0 + 0))), ← key]
  exact (modelIso_castDet _ _ ((G'.m_sesW f hf).hasRank hr (hjq.hasRank hV1 hV2)) hk0 _ _ _ _
    (by omega) (by omega) _).symm

end GDiv


namespace GDiv

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B B' B'' : CBun R A0 A1}

lemma stepN_reι (G1 : GDiv B B') (G2 : GDiv B' B'') (G : GDiv B B'')
    (hι0 : G.ι0 = G2.ι0 ∘ₗ G1.ι0) (hι1 : G.ι1 = G2.ι1 ∘ₗ G1.ι1) [Module.Finite R G.V]
    [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v) (x : B''.lam) :
    (reι G1 G2 G hι0 hι1).stepN hV x = G.stepN hV x := by
  obtain ⟨K0, K1, ι0, ι1, π0, π1, dK, hιG, hπG, inj0, inj1, ex0, ex1, surj0, h1G⟩ := G
  cases hι0
  cases hι1
  rfl

/-- The inverse of `stepN` through any window. -/
lemma stepN_symm_eq_stepW (G : GDiv B B') [Module.Finite R G.V] [Module.Projective R G.V]
    {v : ℕ} (hV : HasRank (R := R) G.V v) {k : ℕ} (f : (Fin k → R) →ₗ[R] B.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B.r0 B.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B.r0 B.r1) f)] [Module.Projective R (fpP0 (cech2 B.r0 B.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B.r0 B.r1) f) r) (y : B.lam ⊗[R] ⋀[R]^v G.V) :
    (G.stepN hV).symm y = (-1 : R) ^ (k * v) • (G.stepW hV f hf hr).symm y := by
  rw [LinearEquiv.symm_apply_eq, G.stepN_eq_stepW hV f hf hr, LinearEquiv.map_smul,
    LinearEquiv.apply_symm_apply, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_smul]

set_option maxHeartbeats 8000000 in
/-- **Composition of normalized divisor steps** (no sign):
`stepN_G⁻¹(φ ⊗ (ν₁ ∧ ν₂)) = stepN_{G₂}⁻¹(stepN_{G₁}⁻¹(φ ⊗ ν₁) ⊗ ν₂)`. -/
theorem stepN_comp (G1 : GDiv B B') (G2 : GDiv B' B'') (G : GDiv B B'')
    (hι0 : G.ι0 = G2.ι0 ∘ₗ G1.ι0) (hι1 : G.ι1 = G2.ι1 ∘ₗ G1.ι1)
    [Module.Finite R G1.V] [Module.Projective R G1.V] [Module.Finite R G2.V]
    [Module.Projective R G2.V] [Module.Finite R G.V] [Module.Projective R G.V]
    (j : G1.V →ₗ[R] G.V) (q : G.V →ₗ[R] G2.V) (hjq : ShortExact j q)
    (κ0 : G1.K0 →ₗ[R] G.K0) (hκ : κ0 ∘ₗ G1.π0 = G.π0 ∘ₗ G2.ι0) (hj : ∀ x, (j x).1 = κ0 x.1)
    (μ0 : G.K0 →ₗ[R] G2.K0) (hμ : μ0 ∘ₗ G.π0 = G2.π0) (hq : ∀ x, (q x).1 = μ0 x.1)
    {v1 v2 : ℕ} (hV1 : HasRank (R := R) G1.V v1) (hV2 : HasRank (R := R) G2.V v2)
    (φ : B.lam) (ν1 : ⋀[R]^v1 G1.V) (ν2 : ⋀[R]^v2 G2.V) :
    (G.stepN (hjq.hasRank hV1 hV2)).symm (φ ⊗ₜ detMulEquiv hjq hV1 hV2 (ν1 ⊗ₜ ν2)) =
      (G2.stepN hV2).symm ((G1.stepN hV1).symm (φ ⊗ₜ ν1) ⊗ₜ ν2) := by
  haveI : Module.Finite R (fpP0 (cech2 B.r0 B.r1) B.u1) := Module.Finite.equiv (fpEquiv B.model)
  haveI : Module.Projective R (fpP0 (cech2 B.r0 B.r1) B.u1) :=
    Module.Projective.of_equiv (fpEquiv B.model)
  have hf : ∀ z, ∃ y c, z = B.u1 y - cech2 B.r0 B.r1 c := fun z => by
    obtain ⟨⟨y, c⟩, hyc⟩ := B.model.surj z
    exact ⟨y, c, hyc.symm⟩
  have hr := HasRank.of_equiv (fpEquiv B.model) B.hP0
  haveI := (G1.m_sesW B.u1 hf).finite
  haveI := (G1.m_sesW B.u1 hf).projective
  have hV := hjq.hasRank hV1 hV2
  have e1 : (G.stepN hV).symm (φ ⊗ₜ detMulEquiv hjq hV1 hV2 (ν1 ⊗ₜ ν2)) =
      ((reι G1 G2 G hι0 hι1).stepN hV).symm (φ ⊗ₜ detMulEquiv hjq hV1 hV2 (ν1 ⊗ₜ ν2)) := by
    rw [LinearEquiv.symm_apply_eq, ← stepN_reι G1 G2 G hι0 hι1, LinearEquiv.apply_symm_apply]
  rw [e1, stepN_symm_eq_stepW (reι G1 G2 G hι0 hι1) hV B.u1 hf hr, stepW_comp G1 G2 G hι0 hι1 j q hjq κ0 hκ hj μ0 hμ hq
    hV1 hV2 B.u1 hf hr, stepN_symm_eq_stepW G2 hV2 (G1.ι1 ∘ₗ B.u1) (G1.hfW B.u1 hf)
    ((G1.m_sesW B.u1 hf).hasRank hr hV1), stepN_symm_eq_stepW G1 hV1 B.u1 hf hr, ← smul_tmul',
    LinearEquiv.map_smul, smul_smul]
  congr 1
  rw [← pow_add]; congr 1; ring

end GDiv

end ArithCoh.Deligne
