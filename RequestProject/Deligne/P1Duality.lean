import RequestProject.Deligne.TwoChartDuality
import RequestProject.Deligne.NormVirtual
import RequestProject.Geometry.P1Residue

/-!
# Serre duality on `ℙ¹_R` in two-chart Čech form, from the residue (D4b-2, part 3)

Over any commutative ring `R`. We use `main`'s two-chart Čech complexes of `O(n)` on `ℙ¹_R`
(`Geometry/P1Cech.lean`): `cechD n : R[x] e₀ × R[y] e∞ → R[x, x⁻¹] e₀`. They are the
two-chart complexes `cech2 res0 (resInf n)` of `TwoChart.lean` (`cechD_eq_cech2`).

* **The residue pairing** `laurentRes c c' = Res_{x=0}(c c' dx) = Σₖ cₖ c'_{−1−k}`. It satisfies
  the residue theorem on the cover for `L = O(n)`, `L' = O(−n−2)`, `ω = O(−2)`:
  `laurentRes_van0` (forms regular on `U₀` have no residue at `0`) and `laurentRes_van1` (forms
  regular on `U∞`).
* `isQIso_retract`: a deformation retraction onto a complex with zero differential is a
  quasi-isomorphism. Applied to `main`'s `cech_deformation_retract`, the finite free
  representatives `Pₙ = [R^{h⁰} →0 R^{h¹}]` are models of `Č(O(n))`.
* **`p1_isSerreDuality`**: Serre duality for `ℙ¹_R` in the sense of `TwoChartDuality.lean`. The
  residue pairing induces a quasi-isomorphism `Č(O(−n−2)) → Pₙ^∨[−1]`. On the representatives
  the Gram matrix is the identity, as in `main`'s `serrePairing_basis`.
* **`p1SerreDet`**: `det Rf_* O(−n−2) ≅ det Rf_* O(n)`, through `serreDet`.

**Reuse.** `main`'s `P1Cech`/`P1Cohomology` (`cechD`, `res0`, `resInf`, `h0SectionC`,
`h1LiftC`, the projections `h0CoordC`, `h1CoordC`, `homotopyC`, `cech_deformation_retract`,
`h0rank_neg_sub_two`, `h1rank_neg_sub_two`). The residue pairing is the two-sided version of
`main`'s `resPairC`.
-/

noncomputable section

open TensorProduct Module ArithCoh.P1Cech ArithCoh.P1

namespace ArithCoh.Deligne

universe u

variable {R : Type u} [CommRing R]

/-! ### Retractions onto complexes with zero differential -/

section Retract

variable {P0 P1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dC : C0 →ₗ[R] C1} {i0 : P0 →ₗ[R] C0} {i1 : P1 →ₗ[R] C1} {p0 : C0 →ₗ[R] P0}
  {p1 : C1 →ₗ[R] P1} {h : C1 →ₗ[R] C0}

/-- **A deformation retraction onto a complex with zero differential is a quasi-isomorphism.** -/
theorem isQIso_retract (hi : dC ∘ₗ i0 = 0) (hpi1 : p1 ∘ₗ dC = 0) (hpi0 : p0 ∘ₗ i0 = LinearMap.id)
    (hpi1' : p1 ∘ₗ i1 = LinearMap.id) (hh0 : i0 ∘ₗ p0 + h ∘ₗ dC = LinearMap.id)
    (hh1 : i1 ∘ₗ p1 + dC ∘ₗ h = LinearMap.id) :
    IsQIso (0 : P0 →ₗ[R] P1) dC i0 i1 where
  inj x y hxy := by
    have := congrArg (fun z => p0 z.2) hxy
    simp only [coneIn_apply] at this
    have e := fun z => LinearMap.congr_fun hpi0 z
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at e
    rwa [e, e] at this
  exact := by
    intro w
    constructor
    · intro hw
      simp only [coneOut_apply, sub_eq_zero] at hw
      have hy : w.1 = 0 := by
        have := congrArg p1 hw
        rw [show p1 (i1 w.1) = w.1 from LinearMap.congr_fun hpi1' w.1,
          show p1 (dC w.2) = 0 from LinearMap.congr_fun hpi1 w.2] at this
        exact this
      refine ⟨p0 w.2, ?_⟩
      have h2 := LinearMap.congr_fun hh0 w.2
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h2
      rw [← hw, hy, map_zero, map_zero, add_zero] at h2
      ext
      · simp [hy]
      · exact h2
    · rintro ⟨x, rfl⟩
      simpa using LinearMap.congr_fun hi x
  surj z := by
    refine ⟨(p1 z, -h z), ?_⟩
    have := LinearMap.congr_fun hh1 z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at this
    simp only [coneOut_apply, map_neg, sub_neg_eq_add]
    exact this

end Retract

/-! ### The residue pairing on `R[x, x⁻¹]` -/

section Residue

/-- **The residue pairing** `(c, c') ↦ Res_{x=0}(c c' dx) = Σₖ cₖ c'_{−1−k}`. -/
def laurentRes : (ℤ →₀ R) →ₗ[R] (ℤ →₀ R) →ₗ[R] R :=
  Finsupp.lsum R (fun k : ℤ => LinearMap.toSpanSingleton R _ (Finsupp.lapply (-1 - k)))

lemma laurentRes_apply (c c' : ℤ →₀ R) : laurentRes c c' = c.sum (fun k r => r * c' (-1 - k)) := by
  simp [laurentRes, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]

lemma laurentRes_single (k l : ℤ) (a b : R) :
    laurentRes (Finsupp.single k a) (Finsupp.single l b) = if l = -1 - k then a * b else 0 := by
  rw [laurentRes_apply, Finsupp.sum_single_index (by simp), Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | simp

/-- Forms regular on `U₀` have no residue at `0`. -/
theorem laurentRes_van0 (f g : ℕ →₀ R) : laurentRes (res0 R R f) (res0 R R g) = 0 := by
  rw [laurentRes_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : 0 ≤ k := by
    by_contra hneg
    apply Finsupp.mem_support_iff.mp hk
    rw [res0_apply, if_neg hneg]
  rw [res0_apply (k := -1 - k), if_neg (by omega), mul_zero]

/-- Forms regular on `U∞` have no residue: `O(n)` times `O(−n−2)` lands in `O(−2)`. -/
theorem laurentRes_van1 (n : ℤ) (f g : ℕ →₀ R) :
    laurentRes (resInf R R n f) (resInf R R (-n - 2) g) = 0 := by
  rw [laurentRes_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ n := by
    by_contra hneg
    apply Finsupp.mem_support_iff.mp hk
    rw [resInf_apply, if_neg hneg]
  rw [resInf_apply (k := -1 - k), if_neg (by omega), mul_zero]

end Residue

/-! ### `ℙ¹_R` as two-chart data -/

lemma cechD_eq_cech2 (n : ℤ) : cechD R R n = cech2 (res0 R R) (resInf R R n) := by
  refine LinearMap.ext fun x => ?_
  rw [cechD_apply, cech2_apply]

/-- The finite free representative is a model of `Č(O(n))`. -/
theorem p1_model_isQIso (n : ℤ) :
    IsQIso (PnD R R n) (cechD R R n) (h0SectionC R R n) (h1LiftC R R n) := by
  obtain ⟨-, h2, h3, h4, h5, h6⟩ := cech_deformation_retract (R := R) (M := R) n
  have hp : h1CoordC R R n ∘ₗ cechD R R n = 0 := by rw [h2, PnD, LinearMap.zero_comp]
  have hi : cechD R R n ∘ₗ h0SectionC R R n = 0 := by
    rw [(cech_deformation_retract (R := R) (M := R) n).1, PnD, LinearMap.comp_zero]
  exact isQIso_retract hi hp h3 h4 h5 h6

/-! ### The Gram maps -/

section Gram

/-- A linear map `Rᵃ → (Rᵇ)^∨`, `x ↦ (w ↦ Σ wᵢ x_{e i})`, is bijective. -/
lemma bijective_of_gram {a b : ℕ} (e : Fin b ≃ Fin a) (G : (Fin a → R) →ₗ[R] Module.Dual R (Fin b → R))
    (hG : ∀ x w, G x w = ∑ i, w i * x (e i)) : Function.Bijective G := by
  classical
  constructor
  · intro x y hxy
    funext k
    have := LinearMap.congr_fun hxy (Pi.single (e.symm k) 1)
    rw [hG, hG] at this
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this
  · intro φ
    refine ⟨fun k => φ (Pi.single (e.symm k) 1), LinearMap.ext fun w => ?_⟩
    rw [hG]
    conv_rhs => rw [show w = ∑ i, w i • (Pi.single i (1 : R) : Fin b → R) by
      funext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul, smul_eq_mul]

variable (n : ℤ)

/-- The degree-0 component of `Pₙ^∨ ∘ Φ ∘ ι_{−n−2}`. -/
abbrev gram0 : (Fin (h0rank (-n - 2)) → R) →ₗ[R] Module.Dual R (Fin (h1rank n) → R) :=
  ((h1LiftC R R n).dualMap ∘ₗ phi0 (N1 := ℕ →₀ R) (res0 R R) laurentRes) ∘ₗ h0SectionC R R (-n - 2)

/-- The degree-1 component. -/
abbrev gram1 : (Fin (h1rank (-n - 2)) → R) →ₗ[R] Module.Dual R (Fin (h0rank n) → R) :=
  ((h0SectionC R R n).dualMap ∘ₗ phi1 (M0 := ℕ →₀ R) (resInf R R n) laurentRes) ∘ₗ
    h1LiftC R R (-n - 2)

lemma gram0_apply (x : Fin (h0rank (-n - 2)) → R) (w : Fin (h1rank n) → R) :
    gram0 n x w = ∑ i, w i * x (finCongr (h0rank_neg_sub_two n).symm i) := by
  classical
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, phi0_apply, h1LiftC_apply,
    h0SectionC_apply, map_sum, res0_single, LinearMap.sum_apply, laurentRes_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finCongr_apply, Finset.sum_eq_single (Fin.cast (h0rank_neg_sub_two n).symm i)]
  · rw [if_pos (by simp)]
  · intro j _ hj
    rw [if_neg]
    intro h
    apply hj
    ext
    simp only [Fin.val_cast]
    omega
  · simp

lemma gram1_apply (y : Fin (h1rank (-n - 2)) → R) (z : Fin (h0rank n) → R) :
    gram1 n y z = ∑ i, z i * y (finCongr (h1rank_neg_sub_two n).symm i) := by
  classical
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply, phi1_apply, h1LiftC_apply,
    h0SectionC_apply, map_sum, resInf_single, LinearMap.sum_apply, laurentRes_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finCongr_apply, Finset.sum_eq_single (Fin.cast (h1rank_neg_sub_two n).symm i)]
  · rw [if_pos]
    have hi : (i : ℕ) < (n + 1).toNat := i.2
    have hn : 0 ≤ n := by omega
    simp only [Fin.val_cast, Fin.coe_cast]
    omega
  · intro j _ hj
    rw [if_neg]
    intro h
    apply hj
    ext
    have hi : (i : ℕ) < (n + 1).toNat := i.2
    have hn : 0 ≤ n := by omega
    simp only [Fin.val_cast, Fin.coe_cast]
    omega
  · simp

end Gram

/-! ### Serre duality for `ℙ¹_R` -/

theorem p1_isSerreDuality (n : ℤ) :
    IsSerreDuality (resInf R R n) (res0 R R) (resInf R R (-n - 2)) laurentRes (PnD R R n)
      (h0SectionC R R n) (h1LiftC R R n) := by
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := cech_deformation_retract (R := R) (M := R) n
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := cech_deformation_retract (R := R) (M := R) (-n - 2)
  set g0 := (h1LiftC R R n).dualMap ∘ₗ phi0 (N1 := ℕ →₀ R) (res0 R R) laurentRes
  set g1 := (h0SectionC R R n).dualMap ∘ₗ phi1 (M0 := ℕ →₀ R) (resInf R R n) laurentRes
  have hdT : dualD (PnD R R n) = 0 := by
    refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
    simp [dualD, PnD]
  -- `g` is a chain map with values in a complex with zero differential
  have hchain : dualD (PnD R R n) ∘ₗ g0 = g1 ∘ₗ cechD R R (-n - 2) := by
    rw [cechD_eq_cech2]
    exact dualComp_chain (res0 R R) (resInf R R n) (res0 R R) (resInf R R (-n - 2)) laurentRes
      (PnD R R n) (h0SectionC R R n) (h1LiftC R R n) laurentRes_van0 (laurentRes_van1 n)
      (by rw [← cechD_eq_cech2, h1])
  have hg1d : g1 ∘ₗ cechD R R (-n - 2) = 0 := by rw [← hchain, hdT, LinearMap.zero_comp]
  -- `g ∘ ι'` is an isomorphism of complexes with zero differential
  have hb0 := bijective_of_gram _ (gram0 (R := R) n) (gram0_apply n)
  have hb1 := bijective_of_gram _ (gram1 (R := R) n) (gram1_apply n)
  have hgι : IsQIso (PnD R R (-n - 2)) (dualD (PnD R R n)) (g0 ∘ₗ h0SectionC R R (-n - 2))
      (g1 ∘ₗ h1LiftC R R (-n - 2)) := by
    have := isQIso_of_iso (LinearEquiv.ofBijective _ hb0) (LinearEquiv.ofBijective _ hb1)
      (d := PnD R R (-n - 2)) (d' := dualD (PnD R R n)) (by rw [hdT]; simp [PnD])
    exact this
  -- `π'` is a quasi-isomorphism
  have hι' := p1_model_isQIso (R := R) (-n - 2)
  have hπ' : IsQIso (cechD R R (-n - 2)) (PnD R R (-n - 2)) (h0CoordC R R (-n - 2))
      (h1CoordC R R (-n - 2)) := by
    refine IsQIso.of_comp (v0 := h0SectionC R R (-n - 2)) (v1 := h1LiftC R R (-n - 2)) h2' hι' ?_
    exact IsQIso.of_homotopy (isQIso_id (cechD R R (-n - 2))) (homotopyC R R (-n - 2))
      h5'.symm h6'.symm
  -- `g ≃ g ι' π'`
  have hcomp := hπ'.comp hgι
  unfold IsSerreDuality
  rw [← cechD_eq_cech2]
  refine IsQIso.of_homotopy hcomp (-(g0 ∘ₗ homotopyC R R (-n - 2))) ?_ ?_
  · refine LinearMap.ext fun c => ?_
    have e := LinearMap.congr_fun h5' c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply]
    rw [eq_sub_of_add_eq e, map_sub]
    simp only [g0, LinearMap.comp_apply]
    abel
  · refine LinearMap.ext fun z => ?_
    have e := LinearMap.congr_fun h6' z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at e
    have hz := LinearMap.congr_fun hg1d (homotopyC R R (-n - 2) z)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hz
    simp only [LinearMap.comp_apply, LinearMap.add_apply, hdT, LinearMap.zero_apply, add_zero]
    rw [eq_sub_of_add_eq e, map_sub, hz, sub_zero]
    simp only [g1, LinearMap.comp_apply]

/-- **Serre duality on determinant lines for `ℙ¹_R`**: `det Rf_* O(−n−2) ≅ det Rf_* O(n)`. -/
def p1SerreDet [Nontrivial R] (n : ℤ) :
    detCx (R := R) (Fin (h0rank (-n - 2)) → R) (Fin (h1rank (-n - 2)) → R)
        (h0rank (-n - 2)) (h1rank (-n - 2)) ≃ₗ[R]
      detCx (R := R) (Fin (h0rank n) → R) (Fin (h1rank n) → R) (h0rank n) (h1rank n) :=
  serreDet (resInf R R n) (res0 R R) (resInf R R (-n - 2)) laurentRes
    (PnD R R n) (h0SectionC R R n) (h1LiftC R R n) (p1_isSerreDuality n)
    (by rw [← cechD_eq_cech2]; exact p1_model_isQIso (-n - 2))
    (hasRank_of_basis (Pi.basisFun R _)) (hasRank_of_basis (Pi.basisFun R _))
    (hasRank_of_basis (Pi.basisFun R _).dualBasis) (hasRank_of_basis (Pi.basisFun R _).dualBasis)

end ArithCoh.Deligne
