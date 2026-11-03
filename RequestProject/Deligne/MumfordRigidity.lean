import RequestProject.Deligne.MumfordP1
import RequestProject.Deligne.MumfordWeierstrass

/-!
# Rigidity: Mumford's isomorphism is unique up to sign (worker C, MT4)

Deligne 9.9(iii) is canonical up to sign; here is the rigidity part, on the instances.

* `iso_eq_unit_smul`, `iso_eq_or_neg` (**general**, line algebra): two isomorphisms `L ≃ M` with
  `L` invertible differ by a unit of `R`; if `Rˣ = {±1}` they agree up to sign.
* **Universal Weierstrass family** over `RUniv = ℤ[a₁,a₂,a₃,a₄,a₆]` (`Rˣ = ±1`, `RUniv_units`):
  `univ_wMumford_unique` (every `λ(𝒪)^{⊗12} ≃ 𝒪` is `± wMumford Wuniv`); `wMumC2_unique_of_units`
  (every `λ(𝒪)^{⊗12} ≃ 𝒪(Δ)` is `± wMumC2`, over any base with units `±1`, e.g. `RUniv`).
* **Base change** (`mumford_family_rigid`, `wMumford_family_rigid`): a family `μ_W`, one for every
  Weierstrass curve over every nontrivial ring, compatible with the base change isomorphisms
  `lambdaPow12BCIso` (`UniversalWeierstrass/BaseChangeIso.lean`; on Deligne's lines transported by
  `wLamEquiv`) is `ε · lambdaPow12Equiv` (resp. `ε · wMumford`) for **one** sign `ε`. The proof:
  `W = Wuniv ⊗_{classify W} k` and rigidity over `RUniv`. `wMumford_baseChange`
  (`lambdaPow12Equiv_baseChange`) shows `wMumford` itself is such a family, so the hypothesis is
  not vacuous. So `wMumford` is canonical up to sign for every pullback of the universal curve,
  i.e. for every Weierstrass curve.
* **`ℙ¹`**: `p1Mumford_unique` (connected base with units `±1`), `p1Mumford_unique_int`
  (`ℙ¹_ℤ`): every `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` is `± p1Mumford`.

**Not proved.** Base change of `p1Mumford` along `ℤ → R` (no base-change isomorphism for the
`P1Cover` lines is available yet), so on `ℙ¹_R` for general `R` uniqueness is only "up to a unit".
Compatibility with `PGL₂` / change of variables is not part of these statements; for the
Weierstrass family it is `universalWeierstrass_mumford_M1` on the old line.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne.RR

section Line

variable {R : Type u} [CommRing R] {L M : Type u} [AddCommGroup L] [Module R L]
  [Module.Invertible R L] [AddCommGroup M] [Module R M]

/-- **Two isomorphisms of a line differ by a unit.** -/
theorem iso_eq_unit_smul (e e' : L ≃ₗ[R] M) : ∃ c : Rˣ, ∀ x, e' x = (c : R) • e x := by
  obtain ⟨r, hr⟩ := (endLineEquiv (R := R) L).surjective (e'.trans e.symm).toLinearMap
  obtain ⟨r', hr'⟩ := (endLineEquiv (R := R) L).surjective (e.trans e'.symm).toLinearMap
  have hψ : ∀ x, e.symm (e' x) = r • x := fun x => (LinearMap.congr_fun hr x).symm
  have hφ : ∀ x, e'.symm (e x) = r' • x := fun x => (LinearMap.congr_fun hr' x).symm
  have hmul : r * r' = 1 := by
    apply (endLineEquiv (R := R) L).injective
    refine LinearMap.ext fun x => ?_
    show (r * r') • x = (1 : R) • x
    rw [one_smul, mul_smul, ← hφ, ← hψ, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  refine ⟨⟨r, r', hmul, by rw [mul_comm]; exact hmul⟩, fun x => ?_⟩
  show e' x = r • e x
  rw [← map_smul, ← hψ, LinearEquiv.apply_symm_apply]

/-- **Rigidity on a base whose units are `±1`**: two isomorphisms of a line agree up to sign. -/
theorem iso_eq_or_neg (hR : ∀ c : Rˣ, (c : R) = 1 ∨ (c : R) = -1) (e e' : L ≃ₗ[R] M) :
    (∀ x, e' x = e x) ∨ (∀ x, e' x = -e x) := by
  obtain ⟨c, hc⟩ := iso_eq_unit_smul e e'
  rcases hR c with h | h
  · exact Or.inl fun x => by rw [hc, h, one_smul]
  · exact Or.inr fun x => by rw [hc, h, neg_one_smul]

end Line

section Weierstrass

open ArithCoh.UniversalWeierstrass

lemma RUniv_units (c : RUnivˣ) : (c : RUniv) = 1 ∨ (c : RUniv) = -1 := RUniv_isUnit c c.isUnit

/-- **Rigidity over `ℤ[a₁,a₂,a₃,a₄,a₆]`**: any two isomorphisms `λ(𝒪)^{⊗12} ≃ W` for the universal
Weierstrass curve differ by `±1`. -/
theorem univ_mumford_eq_or_neg {Wt : Type} [AddCommGroup Wt] [Module RUniv Wt]
    (μ μ' : MumfordIso RUniv (rrLamO (SerreData.weierstrassData Wuniv)) Wt) :
    (∀ x, μ' x = μ x) ∨ (∀ x, μ' x = -μ x) :=
  iso_eq_or_neg RUniv_units μ μ'

/-- Every isomorphism `λ(𝒪)^{⊗12} ≃ 𝒪` of the universal curve is `± wMumford`. -/
theorem univ_wMumford_unique (μ : MumfordIso RUniv (rrLamO (SerreData.weierstrassData Wuniv)) RUniv) :
    (∀ x, μ x = wMumford Wuniv x) ∨ (∀ x, μ x = -wMumford Wuniv x) :=
  univ_mumford_eq_or_neg (wMumford Wuniv) μ

/-- **Rigidity for `wMumC2`** over any base `k` whose units are `±1` (e.g. `RUniv`, by
`RUniv_units`, with `Δ` a non-zero-divisor there): every isomorphism `λ(𝒪)^{⊗12} ≃ 𝒪(Δ)` is
`± wMumC2`. -/
theorem wMumC2_unique_of_units {k : Type} [CommRing k] [Nontrivial k]
    (hk : ∀ c : kˣ, (c : k) = 1 ∨ (c : k) = -1) {W : WeierstrassCurve k}
    (hΔ : W.Δ ∈ nonZeroDivisors k)
    (μ : MumfordIso k (rrLamO (SerreData.weierstrassData W)) (c2Line W)) :
    (∀ x, μ x = wMumC2 hΔ x) ∨ (∀ x, μ x = -wMumC2 hΔ x) :=
  iso_eq_or_neg hk (wMumC2 hΔ) μ

lemma Wuniv_Δ_nzd : Wuniv.Δ ∈ nonZeroDivisors RUniv :=
  mem_nonZeroDivisors_of_ne_zero Wuniv_Δ_ne_zero

end Weierstrass

section Family

open ArithCoh.UniversalWeierstrass

/-- **Rigidity with base change, Weierstrass family.** Let `μ_W : λ(𝒪)^{⊗12} ≃ 𝒪` (old line
`lambdaPow12`) be given for every Weierstrass curve over every nontrivial ring, compatibly with
base change: `μ_{W_{k'}}(BC(1 ⊗ x)) = μ_W(x)` along `lambdaPow12BCIso` for every `k → k'`. Then
`μ = ε · lambdaPow12Equiv` for one sign `ε` for all curves. Proof: rigidity over `RUniv` and
`W = Wuniv ⊗_{classify W} k`. -/
theorem mumford_family_rigid
    (μ : ∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      lambdaPow12 W ≃ₗ[k] k)
    (hμ : ∀ (k k' : Type) [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k']
      [Algebra k k'] (W : WeierstrassCurve k) (x : lambdaPow12 W),
      μ k' (W.baseChange k') (lambdaPow12BCIso W (1 ⊗ₜ x)) = algebraMap k k' (μ k W x)) :
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x : lambdaPow12 W),
        μ k W x = lambdaPow12Equiv W x) ∨
      (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x : lambdaPow12 W),
        μ k W x = -lambdaPow12Equiv W x) := by
  -- every `μ_W` is multiplication by its value on the generator `ell^{⊗12}`
  have key : ∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x : lambdaPow12 W),
      μ k W x = μ k W (ellPow12 W) • lambdaPow12Equiv W x := by
    intro k _ _ W x
    have hb : ∀ i, lambdaPow12Basis W i = ellPow12 W := fun i => by
      rw [Subsingleton.elim i default]
      rw [lambdaPow12Basis, Basis.piTensorProduct_apply, ellPow12]
      simp only [lambdaBasis_apply]
    have := LinearMap.congr_fun ((lambdaPow12Basis W).ext (f₁ := (μ k W).toLinearMap)
      (f₂ := (μ k W (ellPow12 W)) • (lambdaPow12Equiv W).toLinearMap) fun i => by
        simp [hb, lambdaPow12Equiv_ellPow12]) x
    simpa using this
  -- the universal value is a unit of `ℤ[a]`, hence `±1`
  set c := μ RUniv Wuniv (ellPow12 Wuniv) with hc
  have hcu : c = 1 ∨ c = -1 := by
    apply RUniv_isUnit
    obtain ⟨x, hx⟩ := (μ RUniv Wuniv).surjective 1
    rw [key, smul_eq_mul] at hx
    exact IsUnit.of_mul_eq_one _ hx
  -- every curve is a base change of the universal one
  have base : ∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      μ k W (ellPow12 W) = classify W c := by
    intro k _ _ W
    letI : Algebra RUniv k := (classify W).toAlgebra
    have hW : Wuniv.baseChange k = W := Wuniv_map_classify W
    have h := hμ RUniv k Wuniv (ellPow12 Wuniv)
    rw [lambdaPow12BCIso_one_ellPow12] at h
    have h2 : μ k (Wuniv.baseChange k) (ellPow12 (Wuniv.baseChange k)) = classify W c := h
    have h3 : ∀ W' : WeierstrassCurve k, Wuniv.baseChange k = W' →
        μ k W' (ellPow12 W') = classify W c := fun W' e => e ▸ h2
    exact h3 W hW
  rcases hcu with h | h
  · left
    intro k _ _ W x
    rw [key, base, h, map_one, one_smul]
  · right
    intro k _ _ W x
    rw [key, base, h, map_neg, map_one, neg_one_smul]

/-- The old trivialization `lambdaPow12Equiv` is compatible with base change. -/
theorem lambdaPow12Equiv_baseChange {k k' : Type} [CommRing k] [Nontrivial k] [CommRing k']
    [Nontrivial k'] [Algebra k k'] (W : WeierstrassCurve k) (x : lambdaPow12 W) :
    lambdaPow12Equiv (W.baseChange k') (lambdaPow12BCIso W (1 ⊗ₜ x)) =
      algebraMap k k' (lambdaPow12Equiv W x) := by
  have hx : x = lambdaPow12Equiv W x • ellPow12 W := by
    apply (lambdaPow12Equiv W).injective
    rw [LinearEquiv.map_smul, lambdaPow12Equiv_ellPow12, smul_eq_mul, mul_one]
  conv_lhs => rw [hx]
  rw [TensorProduct.tmul_smul, ← algebraMap_smul k', LinearEquiv.map_smul,
    lambdaPow12BCIso_one_ellPow12, LinearEquiv.map_smul, lambdaPow12Equiv_ellPow12, smul_eq_mul,
    mul_one]

/-- `wMumford` satisfies the base-change hypothesis of `wMumford_family_rigid`. -/
theorem wMumford_baseChange {k k' : Type} [CommRing k] [Nontrivial k] [CommRing k']
    [Nontrivial k'] [Algebra k k'] (W : WeierstrassCurve k)
    (x : ⨂[k]^12 (rrLamO (SerreData.weierstrassData W))) :
    wMumford (W.baseChange k') ((powCongr 12 (wLamEquiv (W.baseChange k'))).symm
      (lambdaPow12BCIso W (1 ⊗ₜ powCongr 12 (wLamEquiv W) x))) = algebraMap k k' (wMumford W x) := by
  rw [wMumford, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, lambdaPow12Equiv_baseChange,
    wMumford, LinearEquiv.trans_apply]

/-- **Rigidity with base change on Deligne's lines.** The same for families
`μ_W : MumfordIso k (rrLamO (weierstrassData W)) k` compatible with the base change
`lambdaPow12BCIso` transported along `wLamEquiv`: `μ = ± wMumford`, one sign for all curves. -/
theorem wMumford_family_rigid
    (μ : ∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      MumfordIso k (rrLamO (SerreData.weierstrassData W)) k)
    (hμ : ∀ (k k' : Type) [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k']
      [Algebra k k'] (W : WeierstrassCurve k) (x : ⨂[k]^12 (rrLamO (SerreData.weierstrassData W))),
      μ k' (W.baseChange k') ((powCongr 12 (wLamEquiv (W.baseChange k'))).symm
        (lambdaPow12BCIso W (1 ⊗ₜ powCongr 12 (wLamEquiv W) x))) = algebraMap k k' (μ k W x)) :
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) x,
        μ k W x = wMumford W x) ∨
      (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) x,
        μ k W x = -wMumford W x) := by
  have h := mumford_family_rigid (fun k _ _ W => (powCongr 12 (wLamEquiv W)).symm.trans (μ k W))
    (fun k k' _ _ _ _ _ W y => by
      have := hμ k k' W ((powCongr 12 (wLamEquiv W)).symm y)
      simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using this)
  rcases h with h | h
  · left
    intro k _ _ W x
    have := h k W (powCongr 12 (wLamEquiv W) x)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using this
  · right
    intro k _ _ W x
    have := h k W (powCongr 12 (wLamEquiv W) x)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] using this

end Family

/-- **Rigidity for `p1Mumford`** on `ℙ¹_R` over a connected base whose units are `±1`: every
isomorphism `λ(𝒪)^{⊗12} ≃ ⟨ω, ω⟩` is `± p1Mumford`. -/
theorem p1Mumford_unique {R : Type u} [CommRing R] [Nontrivial R]
    [PreconnectedSpace (PrimeSpectrum R)] (hR : ∀ c : Rˣ, (c : R) = 1 ∨ (c : R) = -1)
    (μ : MumfordIso R ((P1Cover.self : P1Cover R).L 1).lam
      ((P1Cover.self : P1Cover R).pr (P1Cover.sθ R * P1Cover.sθ R)
        (P1Cover.sθ R * P1Cover.sθ R))) :
    (∀ x, μ x = P1Cover.p1Mumford x) ∨ (∀ x, μ x = -P1Cover.p1Mumford x) :=
  iso_eq_or_neg hR P1Cover.p1Mumford μ

/-- **`ℙ¹_ℤ`**: `p1Mumford` is the unique isomorphism up to sign. -/
theorem p1Mumford_unique_int
    (μ : MumfordIso ℤ ((P1Cover.self : P1Cover ℤ).L 1).lam
      ((P1Cover.self : P1Cover ℤ).pr (P1Cover.sθ ℤ * P1Cover.sθ ℤ)
        (P1Cover.sθ ℤ * P1Cover.sθ ℤ))) :
    (∀ x, μ x = P1Cover.p1Mumford x) ∨ (∀ x, μ x = -P1Cover.p1Mumford x) :=
  p1Mumford_unique (fun c => by rcases Int.units_eq_one_or c with h | h <;> simp [h]) μ

end ArithCoh.Deligne.RR
