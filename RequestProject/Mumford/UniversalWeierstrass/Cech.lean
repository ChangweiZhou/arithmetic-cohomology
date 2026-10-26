import RequestProject.Mumford.UniversalWeierstrass.Charts

/-!
# Čech cohomology of `𝒪` on a Weierstrass cubic, computed exactly

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

The Čech complex of `𝒪` for the standard cover `{D₊(Z), D₊(Y)}` of the projective
Weierstrass cubic `E_W` is the two-term complex

  `cechD W : O(D₊Z) × O(D₊Y) → O(D₊Y ∩ D₊Z)`, `(f, g) ↦ f| − g|`.

With the monomial bases of `Charts.lean`, `resZ` sends `x^i y^n ↦ x^i y^n` (`n ≥ 0`) and
`resY` sends `x'^i z^n ↦ x^i y^(−n−i)`. The only overlap monomial hit by neither is
`x² y⁻¹`, and the only monomial hit by both is `1`. Hence, over EVERY nontrivial
commutative ring `k`, including all singular fibres:

* `H⁰ = ker cechD` is free of rank one on `(1, 1)` (`h0Equiv`);
* `H¹ = coker cechD` is free of rank one on the class `xi W = [x² / y]` (`h1Equiv`).

We also prove that `resZ` exhibits the overlap ring as the localisation of the affine chart
ring at `y` (`ovRing_isLocalization`), so `OvRing W` really is `O(D₊Y ∩ D₊Z)`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

/-! ### Abstract coordinate lemma -/

section Abstract

variable {k M V α ι : Type*} [CommRing k] [AddCommGroup M] [Module k M] [AddCommGroup V]
  [Module k V]

/-- A linear map sending basis vectors to basis vectors acts on coordinates by `mapDomain`. -/
lemma repr_map_of_basis (bM : Module.Basis α k M) (e : Module.Basis ι k V) (j : α → ι)
    (f : M →ₗ[k] V) (hf : ∀ a, f (bM a) = e (j a)) (x : M) :
    e.repr (f x) = Finsupp.mapDomain j (bM.repr x) := by
  have : (e.repr.toLinearMap ∘ₗ f) = (Finsupp.lmapDomain k k j) ∘ₗ bM.repr.toLinearMap := by
    refine bM.ext fun a => ?_
    simp [hf, Finsupp.mapDomain_single]
  exact LinearMap.congr_fun this x

end Abstract

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- Index of the image of `x^i y^n` under `resZ`. -/
def jZ (p : ℕ × Fin 3) : ℤ × Fin 3 := ((p.1 : ℤ), p.2)

/-- Index of the image of `x'^i z^n` under `resY`. -/
def jY (p : ℕ × Fin 3) : ℤ × Fin 3 := (-(p.1 : ℤ) - (p.2 : ℕ), p.2)

lemma jZ_injective : Function.Injective jZ := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [jZ, Prod.mk.injEq, Nat.cast_inj] at h
  rw [h.1, h.2]

lemma jY_injective : Function.Injective jY := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  simp only [jY, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have : (a : ℤ) = b := by linarith
  rw [Nat.cast_inj.mp this]

/-- The index of `x² y⁻¹`. -/
def i₀ : ℤ × Fin 3 := (-1, 2)

lemma i₀_notin_range_jZ : i₀ ∉ Set.range jZ := by
  rintro ⟨⟨n, i⟩, h⟩
  simp only [jZ, i₀, Prod.mk.injEq] at h
  omega

lemma i₀_notin_range_jY : i₀ ∉ Set.range jY := by
  rintro ⟨⟨n, i⟩, h⟩
  simp only [jY, i₀, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  simp at h1
  omega

/-- Every other overlap index is hit by one of the two charts. -/
lemma mem_range_of_ne_i₀ (q : ℤ × Fin 3) (hq : q ≠ i₀) :
    q ∈ Set.range jZ ∨ q ∈ Set.range jY := by
  obtain ⟨m, i⟩ := q
  by_cases hm : 0 ≤ m
  · left; exact ⟨(m.toNat, i), by simp [jZ, Int.toNat_of_nonneg hm]⟩
  · by_cases hm' : m ≤ -(i : ℕ)
    · right
      refine ⟨((-m - (i : ℕ)).toNat, i), ?_⟩
      simp only [jY, Prod.mk.injEq, and_true]
      rw [Int.toNat_of_nonneg (by omega)]; ring
    · exfalso; apply hq
      have hi : (i : ℕ) < 3 := i.isLt
      have : (i : ℕ) = 2 := by omega
      have hm1 : m = -1 := by omega
      subst hm1
      simp only [i₀, Prod.mk.injEq, true_and]
      exact Fin.ext this

lemma repr_resZ (f : ZRing W) :
    (ovBasis W).repr (resZ W f) = Finsupp.mapDomain jZ ((zBasis W).repr f) :=
  repr_map_of_basis _ _ _ (resZ W).toLinearMap (fun p => resZ_basis W p.1 p.2) f

lemma repr_resY (g : YRing W) :
    (ovBasis W).repr (resY W g) = Finsupp.mapDomain jY ((yBasis W).repr g) :=
  repr_map_of_basis _ _ _ (resY W).toLinearMap (fun p => resY_basis W p.1 p.2) g

/-! ### The Čech complex -/

/-- The Čech differential `(f, g) ↦ f| − g|`. -/
def cechD : (ZRing W × YRing W) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ LinearMap.fst k _ _ - (resY W).toLinearMap ∘ₗ LinearMap.snd k _ _

@[simp] lemma cechD_apply (f : ZRing W) (g : YRing W) :
    cechD W (f, g) = resZ W f - resY W g := rfl

/-- `H⁰(E_W, 𝒪)` computed by the Čech complex. -/
abbrev H0 := LinearMap.ker (cechD W)

/-- `H¹(E_W, 𝒪)` computed by the Čech complex. -/
abbrev H1 := OvRing W ⧸ LinearMap.range (cechD W)

/-- The coefficient of `x² y⁻¹`. -/
def coeffXi : OvRing W →ₗ[k] k := Finsupp.lapply i₀ ∘ₗ (ovBasis W).repr.toLinearMap

lemma coeffXi_resZ (f : ZRing W) : coeffXi W (resZ W f) = 0 := by
  simp only [coeffXi, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lapply_apply, repr_resZ]
  exact Finsupp.mapDomain_notin_range _ _ i₀_notin_range_jZ

lemma coeffXi_resY (g : YRing W) : coeffXi W (resY W g) = 0 := by
  simp only [coeffXi, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lapply_apply, repr_resY]
  exact Finsupp.mapDomain_notin_range _ _ i₀_notin_range_jY

lemma coeffXi_basis (q : ℤ × Fin 3) : coeffXi W (ovBasis W q) = if q = i₀ then 1 else 0 := by
  simp only [coeffXi, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lapply_apply, Module.Basis.repr_self, Finsupp.single_apply]

lemma basis_mem_range (q : ℤ × Fin 3) (hq : q ≠ i₀) :
    ovBasis W q ∈ LinearMap.range (cechD W) := by
  rcases mem_range_of_ne_i₀ q hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact ⟨(zBasis W p, 0), by simp [resZ_basis W p.1 p.2, jZ]⟩
  · exact ⟨(0, -yBasis W p), by simp [resY_basis W p.1 p.2, jY]⟩

/-- The image of the Čech differential is exactly the kernel of the `x² y⁻¹`-coefficient. -/
lemma range_cechD : LinearMap.range (cechD W) = LinearMap.ker (coeffXi W) := by
  apply le_antisymm
  · rintro _ ⟨⟨f, g⟩, rfl⟩
    simp [LinearMap.mem_ker, coeffXi_resZ, coeffXi_resY]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    rw [← (ovBasis W).linearCombination_repr v, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun q _ => ?_
    by_cases hq : q = i₀
    · subst hq
      have : (ovBasis W).repr v i₀ = 0 := hv
      simp [this]
    · exact Submodule.smul_mem _ _ (basis_mem_range W q hq)

lemma coeffXi_surjective : Function.Surjective (coeffXi W) := fun c =>
  ⟨c • ovBasis W i₀, by simp [coeffXi_basis]⟩

/-- `H¹(E_W, 𝒪) ≅ k`, by the coefficient of `x² y⁻¹`. -/
def h1Equiv : H1 W ≃ₗ[k] k :=
  (Submodule.quotEquivOfEq _ _ (range_cechD W)).trans
    ((coeffXi W).quotKerEquivOfSurjective (coeffXi_surjective W))

lemma h1Equiv_mk (v : OvRing W) :
    h1Equiv W (Submodule.Quotient.mk v) = coeffXi W v := rfl

/-- The generator `[x² / y]` of `H¹(E_W, 𝒪)`. -/
def xi : H1 W := Submodule.Quotient.mk (ovBasis W i₀)

lemma h1Equiv_xi : h1Equiv W (xi W) = 1 := by
  rw [xi, h1Equiv_mk, coeffXi_basis, if_pos rfl]

lemma xi_eq : (ovBasis W i₀) =
    ovY W (-1) * AdjoinRoot.root (ovPoly W) ^ 2 := by
  rw [i₀, ovBasis_apply]; rfl

/-! ### `H⁰` -/

lemma zBasis_zero : zBasis W (0, 0) = 1 := by simp [zBasis_apply]

lemma yBasis_zero : yBasis W (0, 0) = 1 := by simp [yBasis_apply]

lemma one_mem_H0 : ((1 : ZRing W), (1 : YRing W)) ∈ H0 W := by
  simp [LinearMap.mem_ker]

/-- The constant section `(1, 1)`. -/
def one0 : H0 W := ⟨(1, 1), one_mem_H0 W⟩

lemma jZ_eq_jY {p q : ℕ × Fin 3} (h : jZ p = jY q) : p = (0, 0) ∧ q = (0, 0) := by
  obtain ⟨a, i⟩ := p; obtain ⟨b, j⟩ := q
  simp only [jZ, jY, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hi : (i : ℕ) = 0 := by omega
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  subst ha hb
  exact ⟨by simp [Fin.ext_iff, hi], by simp [Fin.ext_iff, hi]⟩

/-- A Čech cocycle is a constant. -/
lemma eq_smul_one_of_mem (f : ZRing W) (g : YRing W) (h : resZ W f = resY W g) :
    f = (zBasis W).repr f (0, 0) • 1 ∧ g = (zBasis W).repr f (0, 0) • 1 := by
  have hr := congrArg (ovBasis W).repr h
  rw [repr_resZ, repr_resY] at hr
  have hf : ∀ p, p ≠ (0, 0) → (zBasis W).repr f p = 0 := by
    intro p hp
    have := congrArg (fun c => c (jZ p)) hr
    simp only at this
    rw [Finsupp.mapDomain_apply jZ_injective] at this
    rw [this]
    apply Finsupp.mapDomain_notin_range
    rintro ⟨q, hq⟩
    exact hp (jZ_eq_jY hq.symm).1
  have hg : ∀ q, q ≠ (0, 0) → (yBasis W).repr g q = 0 := by
    intro q hq
    have := congrArg (fun c => c (jY q)) hr
    simp only at this
    rw [Finsupp.mapDomain_apply jY_injective] at this
    rw [← this]
    apply Finsupp.mapDomain_notin_range
    rintro ⟨p, hp⟩
    exact hq (jZ_eq_jY hp).2
  have h00 : (zBasis W).repr f (0, 0) = (yBasis W).repr g (0, 0) := by
    have := congrArg (fun c => c (jZ (0, 0))) hr
    simp only at this
    rw [Finsupp.mapDomain_apply jZ_injective,
      show jZ (0, 0) = jY (0, 0) by simp [jZ, jY], Finsupp.mapDomain_apply jY_injective] at this
    exact this
  constructor
  · conv_lhs => rw [← (zBasis W).linearCombination_repr f]
    rw [← zBasis_zero, ← Finsupp.linearCombination_single]
    congr 1
    ext p
    by_cases hp : p = (0, 0)
    · subst hp; simp
    · rw [hf p hp, Finsupp.single_apply, if_neg (Ne.symm hp)]
  · conv_lhs => rw [← (yBasis W).linearCombination_repr g]
    rw [h00, ← yBasis_zero, ← Finsupp.linearCombination_single]
    congr 1
    ext q
    by_cases hq : q = (0, 0)
    · subst hq; simp
    · rw [hg q hq, Finsupp.single_apply, if_neg (Ne.symm hq)]

/-- The value of a global section (its constant coefficient). -/
def h0Coeff : H0 W →ₗ[k] k :=
  Finsupp.lapply (0, 0) ∘ₗ (zBasis W).repr.toLinearMap ∘ₗ LinearMap.fst k _ _ ∘ₗ
    (H0 W).subtype

/-- `H⁰(E_W, 𝒪) ≅ k`. -/
def h0Equiv : H0 W ≃ₗ[k] k :=
  LinearEquiv.ofLinear (h0Coeff W) (LinearMap.toSpanSingleton k _ (one0 W))
    (by
      ext
      simp [h0Coeff, one0, ← zBasis_zero])
    (by
      ext ⟨⟨f, g⟩, hfg⟩
      · have hm : resZ W f = resY W g := by
          rw [LinearMap.mem_ker, cechD_apply, sub_eq_zero] at hfg; exact hfg
        obtain ⟨h1, -⟩ := eq_smul_one_of_mem W f g hm
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.id_coe, id_eq, one0, SetLike.mk_smul_mk, Prod.smul_mk]
        exact h1.symm
      · have hm : resZ W f = resY W g := by
          rw [LinearMap.mem_ker, cechD_apply, sub_eq_zero] at hfg; exact hfg
        obtain ⟨-, h2⟩ := eq_smul_one_of_mem W f g hm
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
          LinearMap.id_coe, id_eq, one0, SetLike.mk_smul_mk, Prod.smul_mk]
        exact h2.symm)

lemma h0Equiv_one0 : h0Equiv W (one0 W) = 1 := by
  simp [h0Equiv, h0Coeff, one0, ← zBasis_zero]


/-! ### The overlap ring is the localisation of the affine chart at `y` -/

lemma resZ_injective : Function.Injective (resZ W) := by
  intro a b h
  have := congrArg (ovBasis W).repr h
  rw [repr_resZ, repr_resZ] at this
  exact (zBasis W).repr.injective (Finsupp.mapDomain_injective jZ_injective this)

lemma resY_injective : Function.Injective (resY W) := by
  intro a b h
  have := congrArg (ovBasis W).repr h
  rw [repr_resY, repr_resY] at this
  exact (yBasis W).repr.injective (Finsupp.mapDomain_injective jY_injective this)

lemma resZ_y_pow (n : ℕ) : resZ W (AdjoinRoot.of _ X ^ n) = ovY W n := by
  rw [map_pow, resZ_of, zBase_X, ovY_pow, mul_one]

lemma exists_mul_y_pow (v : OvRing W) : ∃ (f : ZRing W) (n : ℕ), v * ovY W n = resZ W f := by
  have hv : v ∈ Submodule.span k (Set.range (ovBasis W)) := by
    rw [(ovBasis W).span_eq]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨m, i⟩, rfl⟩ := hx
    refine ⟨zBasis W ((m + m.natAbs).toNat, i), m.natAbs, ?_⟩
    rw [resZ_basis, ovBasis_apply, ovBasis_apply, Int.toNat_of_nonneg (by omega), ovY_add]
    ring
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, n, hf⟩ := hx
    obtain ⟨g, m, hg⟩ := hy
    refine ⟨f * AdjoinRoot.of _ X ^ m + g * AdjoinRoot.of _ X ^ n, n + m, ?_⟩
    rw [map_add, map_mul, map_mul, resZ_y_pow, resZ_y_pow, ← hf, ← hg, Nat.cast_add, ovY_add]
    ring
  | smul c x _ hx =>
    obtain ⟨f, n, hf⟩ := hx
    exact ⟨c • f, n, by rw [map_smul, ← hf, smul_mul_assoc]⟩

/-- `OvRing W` is the localisation of the affine chart ring `ZRing W` at `y`, via `resZ`:
so the Čech complex above really uses `O(D₊(Y) ∩ D₊(Z)) = O(D₊(Z))[1/y]`. -/
theorem ovRing_isLocalization :
    letI := (resZ W).toRingHom.toAlgebra
    IsLocalization.Away (AdjoinRoot.of (zPoly W) X) (OvRing W) := by
  letI := (resZ W).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (resZ W (AdjoinRoot.of _ X ^ n))
    rw [resZ_y_pow]
    exact IsUnit.of_mul_eq_one (ovY W (-(n : ℤ))) (ovY_mul_neg W n)
  · intro v
    obtain ⟨f, n, hf⟩ := exists_mul_y_pow W v
    refine ⟨⟨f, ⟨AdjoinRoot.of _ X ^ n, n, rfl⟩⟩, ?_⟩
    change v * resZ W (AdjoinRoot.of _ X ^ n) = resZ W f
    rw [resZ_y_pow, hf]
  · intro a b h
    exact ⟨1, by rw [resZ_injective W h]⟩

end ArithCoh.UniversalWeierstrass
