module

public import RequestProject.Arith.TwoTermCone

/-!
# The reversed codifferent-dual complex `RHom(P•, Dinv)[1]`

For a two-term complex `d : P₀ → P₁` of modules over a commutative ring `R` we define

  `R⁰ := P₁† = Hom_R(P₁, Dinv)`,  `R¹ := P₀† = Hom_R(P₀, Dinv)`,  `R² := 0`,
  `d_R (r) := - r ∘ d`,

(`revD`), the algebraic model of `RHom(P•, Dinv)[1]`, with cohomology
`H⁰(R•) = ker d_R`, `H¹(R•) = coker d_R`, `H²(R•) = 0`.

Through AC1 this complex is isomorphic to its `ℤ`-model `P₁^∨ → P₀^∨`, `φ ↦ -(φ ∘ d)`
(`zRevD`); we prove the intertwining and the resulting isomorphisms of cohomology.

We also prove:
* the **chain adjointness** of the sign convention with the compact cone: for the chain-level
  character pairings `⟨(q, x), ψ⟩ = ψ_ℝ(x)` and `⟨y, φ⟩ = φ_ℝ(y)` (values in `ℝ/ℤ`),
  `⟨δ¹(q, x), φ⟩ = ⟨(q, x), d_R φ⟩` and `⟨δ⁰ p, ψ⟩ = 0` (`chain_adjoint_d1`, `chain_adjoint_d0`);
* `H⁰(R•) ≃ F^∨ = Hom_ℤ(F, ℤ)` (`zRevH0_equiv_dual_free`) and, over `R`,
  `H⁰(R•) ≃ F† = Hom_R(F, Dinv)` for the `R`-module `F = coker d / torsion`
  (`revH0_equiv_codifferentDual_free`).
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-! ### The `ℤ`-model -/

section ZModel

variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] (d : P0 →ₗ[ℤ] P1)

/-- The differential `P₁^∨ → P₀^∨`, `φ ↦ -(φ ∘ d)`. -/
def zRevD : (P1 →ₗ[ℤ] ℤ) →ₗ[ℤ] (P0 →ₗ[ℤ] ℤ) := -(LinearMap.lcomp ℤ ℤ d)

@[simp] lemma zRevD_apply (φ : P1 →ₗ[ℤ] ℤ) : zRevD d φ = -(φ ∘ₗ d) := rfl

/-- `H⁰` of the `ℤ`-model: `ker (φ ↦ -(φ ∘ d))`. -/
abbrev zRevH0 : Submodule ℤ (P1 →ₗ[ℤ] ℤ) := LinearMap.ker (zRevD d)

/-- `H¹` of the `ℤ`-model: `P₀^∨ / {φ ∘ d}`. -/
abbrev zRevH1 : Type _ := (P0 →ₗ[ℤ] ℤ) ⧸ LinearMap.range (zRevD d)

/-- `H²` of the reversed complex, whose degree-two term is `0`. -/
abbrev RevH2 : Type := PUnit

lemma mem_zRevH0 (φ : P1 →ₗ[ℤ] ℤ) : φ ∈ zRevH0 d ↔ φ ∘ₗ d = 0 := by
  simp

/-- **Chain adjointness, degree 1 → 2.** With the chain-level pairings
`⟨y, φ⟩ = φ_ℝ(y)` on `Ccmp² × R⁰` and `⟨(q, x), ψ⟩ = ψ_ℝ(x)` on `Ccmp¹ × R¹`,
`⟨δ¹(q, x), φ⟩ = ⟨(q, x), d_R φ⟩` in `ℝ/ℤ`.  This fixes the sign `d_R φ = -(φ ∘ d)`. -/
theorem chain_adjoint_d1 (φ : P1 →ₗ[ℤ] ℤ) (q : P1) (x : ℝ ⊗[ℤ] P0) :
    ((realExt φ (compactConeD1 d (q, x)) : ℝ) : AddCircle (1 : ℝ)) =
      ((realExt (zRevD d φ) x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [compactConeD1_apply, map_sub, realExt_realify, zRevD_apply, realExt_neg, realExt_comp,
    LinearMap.neg_apply, LinearMap.comp_apply, AddCircle.coe_sub, AddCircle.coe_neg]
  have : ((φ q : ℤ) : ℝ) = (φ q : ℤ) • (1 : ℝ) := by simp
  rw [this, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, zero_sub]

/-- **Chain adjointness, degree 0 → 1.** `⟨δ⁰ p, ψ⟩ = ψ_ℝ(ι p) = ψ(p) = 0` in `ℝ/ℤ`
(matching `R² = 0`). -/
theorem chain_adjoint_d0 (ψ : P0 →ₗ[ℤ] ℤ) (p : P0) :
    ((realExt ψ (compactConeD0 d p).2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
  rw [compactConeD0_apply, realExt_realify]
  exact (AddCircle.coe_eq_zero_iff 1).2 ⟨ψ p, by simp⟩

lemma range_le_ker_zRevH0 (φ : zRevH0 d) : LinearMap.range d ≤ LinearMap.ker φ.1 := by
  rintro _ ⟨p, rfl⟩
  exact LinearMap.congr_fun ((mem_zRevH0 d φ.1).1 φ.2) p

/-- Every `ℤ`-valued functional on `coker d` kills the torsion. -/
lemma torCoker_le_ker (g : (P1 ⧸ LinearMap.range d) →ₗ[ℤ] ℤ) : torCoker d ≤ LinearMap.ker g := by
  intro b hb
  obtain ⟨n, hn, hnb⟩ := (mem_torsion_int_iff b).1 hb
  rw [LinearMap.mem_ker]
  have h := congrArg g hnb
  rw [map_zsmul, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hn

/-- **`H⁰(R•)` is the dual of the free quotient `F`.** `ker (φ ↦ -(φ ∘ d)) ≃ Hom_ℤ(F, ℤ)`,
`F = coker d / torsion`: a functional killing `d P₀` descends to `coker d` and kills its torsion
because `ℤ` is torsion-free. -/
def zRevH0_equiv_dual_free : zRevH0 d ≃ₗ[ℤ] (FreeCoker d →ₗ[ℤ] ℤ) where
  toFun φ := (torCoker d).liftQ ((LinearMap.range d).liftQ φ.1 (range_le_ker_zRevH0 d φ))
      (torCoker_le_ker d _)
  invFun g := ⟨g ∘ₗ piF d, by
    rw [mem_zRevH0]
    ext p
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      LinearMap.zero_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self d p)]
    simp⟩
  map_add' φ ψ := by ext q; simp
  map_smul' n φ := by ext q; simp
  left_inv φ := by ext q; simp
  right_inv g := by ext q; simp

end ZModel

/-! ### The codifferent-dual complex over `R` -/

section Codifferent

variable (R : Type*) [CommRing R]
variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [Module R P0] [Module R P1]
  (d : P0 →ₗ[R] P1)

/-- The reversed codifferent-dual differential `d_R : P₁† → P₀†`, `r ↦ -(r ∘ d)`; it is
`R`-linear. -/
def revD : CodifferentDual ℤ R P1 →ₗ[R] CodifferentDual ℤ R P0 :=
  -(LinearMap.lcomp R (Dinv ℤ R) d)

@[simp] lemma revD_apply (r : CodifferentDual ℤ R P1) : revD R d r = -(r ∘ₗ d) := rfl

/-- `H⁰(R•) = ker d_R`. -/
abbrev RevH0 : Submodule R (CodifferentDual ℤ R P1) := LinearMap.ker (revD R d)

/-- `H¹(R•) = coker d_R = P₀† / {r ∘ d}`. -/
abbrev RevH1 : Type _ := CodifferentDual ℤ R P0 ⧸ LinearMap.range (revD R d)

/-- AC1 intertwines the codifferent differential with the `ℤ`-model differential. -/
theorem codifferentDualEquiv_revD (r : CodifferentDual ℤ R P1) :
    codifferentDual_equiv_zDual R P0 (revD R d r) =
      zRevD (d.restrictScalars ℤ) (codifferentDual_equiv_zDual R P1 r) := by
  ext p
  simp [codifferentDual_equiv_zDual]

/-- `H⁰(R•) ≃ H⁰` of the `ℤ`-model, via AC1. -/
def revH0_equiv_zModel : RevH0 R d ≃+ zRevH0 (d.restrictScalars ℤ) where
  toFun r := ⟨codifferentDual_equiv_zDual R P1 r.1, by
    rw [LinearMap.mem_ker, ← codifferentDualEquiv_revD, (LinearMap.mem_ker.1 r.2), map_zero]⟩
  invFun φ := ⟨(codifferentDual_equiv_zDual R P1).symm φ.1, by
    rw [LinearMap.mem_ker]
    apply (codifferentDual_equiv_zDual R P0).injective
    rw [codifferentDualEquiv_revD, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.1 φ.2,
      map_zero]⟩
  left_inv r := by ext1; simp
  right_inv φ := by ext1; simp
  map_add' r s := by ext1; simp

/-- `H¹(R•) ≃ H¹` of the `ℤ`-model, via AC1. -/
def revH1_equiv_zModel : RevH1 R d ≃+ zRevH1 (d.restrictScalars ℤ) :=
  QuotientAddGroup.congr (LinearMap.range (revD R d)).toAddSubgroup
    (LinearMap.range (zRevD (d.restrictScalars ℤ))).toAddSubgroup
    (codifferentDual_equiv_zDual R P0).toAddEquiv (by
      ext ψ
      simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
      constructor
      · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
        exact ⟨codifferentDual_equiv_zDual R P1 r, (codifferentDualEquiv_revD R d r).symm⟩
      · rintro ⟨φ, rfl⟩
        refine ⟨_, ⟨(codifferentDual_equiv_zDual R P1).symm φ, rfl⟩, ?_⟩
        exact (codifferentDualEquiv_revD R d _).trans (by rw [LinearEquiv.apply_symm_apply]))

lemma revH1_equiv_zModel_mk (r : CodifferentDual ℤ R P0) :
    revH1_equiv_zModel R d (Submodule.Quotient.mk r) =
      Submodule.Quotient.mk (codifferentDual_equiv_zDual R P0 r) := rfl


/-- The `ℤ`-torsion of the `R`-module `B = coker d`, as an `R`-submodule. -/
def torCokerR : Submodule R (P1 ⧸ LinearMap.range d) where
  carrier := {b | ∃ n : ℤ, n ≠ 0 ∧ n • b = 0}
  add_mem' := by
    rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
    refine ⟨n * m, mul_ne_zero hn hm, ?_⟩
    rw [smul_add, mul_comm, mul_smul, ha, smul_zero, zero_add, mul_comm, mul_smul, hb, smul_zero]
  zero_mem' := ⟨1, one_ne_zero, smul_zero _⟩
  smul_mem' := by
    rintro c b ⟨n, hn, h⟩
    exact ⟨n, hn, by rw [smul_comm, h, smul_zero]⟩

/-- The free quotient `F = B / T` of `B = coker d`, as an `R`-module. -/
abbrev FreeCokerR : Type _ := (P1 ⧸ LinearMap.range d) ⧸ torCokerR R d

lemma Dinv_zsmul_apply (n : ℤ) (φ : Dinv ℤ R) (b : R) : (n • φ) b = n * φ b := by
  change ((n • (Dinv.toLin φ)) : R →ₗ[ℤ] ℤ) b = _
  rw [LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- `Dinv = Hom_ℤ(R, ℤ)` is torsion-free, so every `R`-linear map `B → Dinv` kills `T`. -/
lemma torCokerR_le_ker (g : (P1 ⧸ LinearMap.range d) →ₗ[R] Dinv ℤ R) :
    torCokerR R d ≤ LinearMap.ker g := by
  rintro b ⟨n, hn, h⟩
  rw [LinearMap.mem_ker]
  have h1 : n • g b = 0 := by rw [← map_zsmul, h, map_zero]
  ext x
  have h2 := congrArg (fun φ : Dinv ℤ R => φ x) h1
  simp only [Dinv_zsmul_apply, Dinv.zero_apply] at h2
  simpa using (mul_eq_zero.1 h2).resolve_left hn

lemma range_le_ker_revH0 (r : RevH0 R d) : LinearMap.range d ≤ LinearMap.ker r.1 := by
  rintro _ ⟨p, rfl⟩
  have := LinearMap.mem_ker.1 r.2
  rw [revD_apply, neg_eq_zero] at this
  exact LinearMap.congr_fun this p

/-- **`H⁰(R•)` is the codifferent dual of `F`.** For an `R`-linear two-term complex,
`ker (r ↦ -(r ∘ d)) ≃ₗ[R] F† = Hom_R(F, Dinv)`, where `F = coker d / torsion` is the free
quotient of the cokernel (as an `R`-module). -/
def revH0_equiv_codifferentDual_free :
    RevH0 R d ≃ₗ[R] CodifferentDual ℤ R (FreeCokerR R d) where
  toFun r := (torCokerR R d).liftQ ((LinearMap.range d).liftQ r.1 (range_le_ker_revH0 R d r))
      (torCokerR_le_ker R d _)
  invFun g := ⟨g ∘ₗ (torCokerR R d).mkQ ∘ₗ (LinearMap.range d).mkQ, by
    rw [LinearMap.mem_ker, revD_apply, neg_eq_zero]
    ext p
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      LinearMap.zero_apply]
    rw [(Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self d p)]
    simp⟩
  map_add' r s := by ext q; simp
  map_smul' c r := by ext q; simp
  left_inv r := by ext q; simp
  right_inv g := by ext q; simp

end Codifferent

end ArithCoh
