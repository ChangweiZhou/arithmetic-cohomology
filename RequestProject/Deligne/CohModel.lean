import RequestProject.Deligne.TwoTermModel
import RequestProject.Mumford.UniversalWeierstrass.Cech

/-!
# The cohomology model, and the Weierstrass regression test

Deligne §1.1 (D1). Let `C = (C⁰ → C¹)` be any two-term complex, with `H⁰ = ker d` and
`H¹ = coker d`. A section `s : H¹ → C¹` of the quotient map (it exists when `H¹` is projective)
gives a quasi-isomorphism from the complex `H⁰ →0 H¹` with zero differential to `C`
(`cohModel_isQIso`). When `H⁰` and `H¹` are finite projective of constant ranks, this is a perfect
model. Through `modelIso`, the determinant of any perfect model of `C` is then canonically
`Hom(det H¹, det H⁰) = det H⁰ ⊗ (det H¹)⁻¹`, independently of `s`.

**Regression test** (`weierstrass_cohModel_isQIso`). For the Čech complex `cechD W` of `𝒪` on
a Weierstrass cubic over any nontrivial ring (`Mumford/UniversalWeierstrass/Cech.lean`), the
section `v ↦ (h1Equiv v) • x²/y` gives a perfect model with `H⁰ ≅ k`, `H¹ ≅ k`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R] {C0 C1 : Type*} [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] (dC : C0 →ₗ[R] C1)

/-- **The cohomology model is a quasi-isomorphism.** -/
theorem cohModel_isQIso (s : (C1 ⧸ LinearMap.range dC) →ₗ[R] C1)
    (hs : (LinearMap.range dC).mkQ ∘ₗ s = LinearMap.id) :
    IsQIso (0 : LinearMap.ker dC →ₗ[R] C1 ⧸ LinearMap.range dC) dC
      (LinearMap.ker dC).subtype s where
  inj x y hxy := Subtype.ext (congrArg Prod.snd hxy)
  exact := by
    intro w
    constructor
    · intro hw
      simp only [coneOut_apply, sub_eq_zero] at hw
      have h1 : w.1 = 0 := by
        have := congrArg (LinearMap.range dC).mkQ hw
        rw [← LinearMap.comp_apply _ s, hs, LinearMap.id_apply] at this
        rw [this, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨w.2, rfl⟩
      have h2 : w.2 ∈ LinearMap.ker dC := by
        rw [LinearMap.mem_ker, ← hw, h1, map_zero]
      exact ⟨⟨w.2, h2⟩, by ext <;> simp [h1]⟩
    · rintro ⟨x, rfl⟩
      simp [x.2]
  surj z := by
    have hz : z - s ((LinearMap.range dC).mkQ z) ∈ LinearMap.range dC := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub,
        ← LinearMap.comp_apply _ s, hs, LinearMap.id_apply, sub_self]
    obtain ⟨c, hc⟩ := hz
    exact ⟨((LinearMap.range dC).mkQ z, -c), by simp [hc]⟩

end ArithCoh.Deligne

/-! ### The Weierstrass regression test -/

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Deligne

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- The section `H¹ → O(D₊Y ∩ D₊Z)`, `v ↦ (h1Equiv v) • x²/y`. -/
def h1Sec : H1 W →ₗ[k] OvRing W :=
  LinearMap.smulRight (h1Equiv W).toLinearMap (ovBasis W i₀)

lemma h1Sec_spec : (LinearMap.range (cechD W)).mkQ ∘ₗ h1Sec W = LinearMap.id := by
  apply LinearMap.ext
  intro v
  apply (h1Equiv W).injective
  simp only [LinearMap.comp_apply, h1Sec, LinearMap.smulRight_apply, LinearEquiv.coe_coe,
    map_smul, LinearMap.id_apply]
  rw [Submodule.mkQ_apply, ← xi, h1Equiv_xi, smul_eq_mul, mul_one]

/-- **Regression**: the Weierstrass Čech complex of `𝒪` has the perfect model `H⁰ →0 H¹`. -/
theorem weierstrass_cohModel_isQIso :
    IsQIso (0 : H0 W →ₗ[k] H1 W) (cechD W) (H0 W).subtype (h1Sec W) :=
  cohModel_isQIso (cechD W) (h1Sec W) (h1Sec_spec W)

lemma hasRank_one_of_equiv {M : Type*} [AddCommGroup M] [Module k M] (e : M ≃ₗ[k] k) :
    HasRank (R := k) M 1 := fun p => by
  rw [rankAtStalk_eq_of_equiv e, rankAtStalk_self]; rfl

theorem weierstrass_H0_rank : HasRank (R := k) (H0 W) 1 := hasRank_one_of_equiv (h0Equiv W)
theorem weierstrass_H1_rank : HasRank (R := k) (H1 W) 1 := hasRank_one_of_equiv (h1Equiv W)

instance : Module.Finite k (H0 W) := Module.Finite.equiv (h0Equiv W).symm
instance : Module.Projective k (H0 W) := Module.Projective.of_equiv (h0Equiv W).symm
instance : Module.Finite k (H1 W) := Module.Finite.equiv (h1Equiv W).symm
instance : Module.Projective k (H1 W) := Module.Projective.of_equiv (h1Equiv W).symm

end ArithCoh.UniversalWeierstrass
