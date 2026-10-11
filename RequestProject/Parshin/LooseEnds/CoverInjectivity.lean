import RequestProject.Parshin.LooseEnds.CompletedInjectivity
import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra

/-!
# The completed cubic cover injects into the formal node, without a domain hypothesis

`PicardInvariantNormalization.completedCoverMap_injective` needs
`IsDomain (SeriesNode s)`, a `ZMod 3` grading on it, injectivity of the base map
and a homogeneous cube unit.  Here: if `s` is a nonzerodivisor of `R` and the cube
unit comes from the completed base, the cover map is injective outright.

The proof reads all nine cube-residue slices of
`expand φ₀ + U² expand φ₁ + U expand φ₂ = (UV - s) ψ`, giving
`φ₀, z φ₁, z φ₂ ∈ (zq - s³)`, and uses that `z` is a nonzerodivisor on the
base node.
-/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.LooseEnds
open PicardToricIntegration MvPowerSeries FermatTameNormalization

variable {R : Type*} [CommRing R]

lemma cubeSlice_add (φ ψ : BivariateSeries R) (r : CubeResidue) :
    cubeSlice (φ + ψ) r = cubeSlice φ r + cubeSlice ψ r := by
  ext d
  change coeff _ (φ + ψ) = coeff _ φ + coeff _ ψ
  exact map_add _ _ _

lemma cubeSlice_mono_expand_self (φ : BivariateSeries R) (r : CubeResidue) :
    cubeSlice (monomial (residueExponent r) 1 * expand 3 (by decide) φ) r = φ := by
  ext d
  change coeff (residueExponent r + 3 • d)
    (monomial (residueExponent r) (1:R) * expand 3 (by decide) φ) = coeff d φ
  rw [coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left, coeff_expand_smul]

lemma cubeSlice_mono_expand_ne (φ : BivariateSeries R) {r r' : CubeResidue} (h : r ≠ r') :
    cubeSlice (monomial (residueExponent r') 1 * expand 3 (by decide) φ) r = 0 := by
  ext d
  change coeff (residueExponent r + 3 • d)
    (monomial (residueExponent r') (1:R) * expand 3 (by decide) φ) = coeff d 0
  rw [map_zero, coeff_monomial_mul]
  split_ifs with hle
  · obtain ⟨i, hi⟩ : ∃ i, r i ≠ r' i := Function.ne_iff.mp h
    rw [one_mul]
    apply coeff_expand_of_not_dvd 3 (by decide) φ (i := i)
    have hl := (Finsupp.le_def.mp hle) i
    have h1 := (r i).isLt
    have h2 := (r' i).isLt
    have hv : (r i).val ≠ (r' i).val := fun e => hi (Fin.ext e)
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      residueExponent, Finsupp.equivFunOnFinite_symm_apply_apply] at hl ⊢
    omega
  · rfl

lemma cubeSlice_expand_ne (φ : BivariateSeries R) {r : CubeResidue} (h : r ≠ 0) :
    cubeSlice (expand 3 (by decide) φ) r = 0 := by
  have : residueExponent (0 : CubeResidue) = 0 := by ext i; simp [residueExponent]
  have h1 := cubeSlice_mono_expand_ne φ h
  rwa [this, monomial_zero_one, one_mul] at h1

/-- Exponent and residue bookkeeping for the nine slices. -/
lemma wrap_pred_table :
    wrapExponent (0 : CubeResidue) = Finsupp.single 0 1 + Finsupp.single 1 1 ∧
    predResidue (0 : CubeResidue) = ![2,2] ∧
    wrapExponent (![1,1] : CubeResidue) = 0 ∧ predResidue (![1,1] : CubeResidue) = 0 ∧
    wrapExponent (![2,2] : CubeResidue) = 0 ∧ predResidue (![2,2] : CubeResidue) = ![1,1] ∧
    wrapExponent (![2,0] : CubeResidue) = Finsupp.single 1 1 ∧
    predResidue (![2,0] : CubeResidue) = ![1,2] ∧
    wrapExponent (![0,1] : CubeResidue) = Finsupp.single 0 1 ∧
    predResidue (![0,1] : CubeResidue) = ![2,0] ∧
    wrapExponent (![1,2] : CubeResidue) = 0 ∧ predResidue (![1,2] : CubeResidue) = ![0,1] ∧
    wrapExponent (![1,0] : CubeResidue) = Finsupp.single 1 1 ∧
    predResidue (![1,0] : CubeResidue) = ![0,2] ∧
    wrapExponent (![2,1] : CubeResidue) = 0 ∧ predResidue (![2,1] : CubeResidue) = ![1,0] ∧
    wrapExponent (![0,2] : CubeResidue) = Finsupp.single 0 1 ∧
    predResidue (![0,2] : CubeResidue) = ![2,1] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
  first
  | (funext i; fin_cases i <;> rfl)
  | (ext i; fin_cases i <;> simp [wrapExponent])

lemma mono_single (i : Fin 2) : (monomial (Finsupp.single i 1) (1:R) : BivariateSeries R) =
    MvPowerSeries.X i := rfl

/-- Nine-slice comparison for the cubic cover. -/
theorem cover_slice_key (s : R) (φ₀ φ₁ φ₂ ψ : BivariateSeries R)
    (h : expand 3 (by decide) φ₀ + monomial (residueExponent ![2,0]) 1 * expand 3 (by decide) φ₁ +
      monomial (residueExponent ![1,0]) 1 * expand 3 (by decide) φ₂ = seriesNodeEquation s * ψ) :
    φ₀ = seriesNodeEquation (s^3) * cubeSlice ψ ![2,2] ∧
    MvPowerSeries.X 0 * φ₁ = seriesNodeEquation (s^3) * cubeSlice ψ ![1,2] ∧
    MvPowerSeries.X 0 * φ₂ = seriesNodeEquation (s^3) * cubeSlice ψ ![0,2] := by
  obtain ⟨w0,p0,w11,p11,w22,p22,w20,p20,w01,p01,w12,p12,w10,p10,w21,p21,w02,p02⟩ :=
    wrap_pred_table
  have sl : ∀ r : CubeResidue, cubeSlice (expand 3 (by decide) φ₀ +
      monomial (residueExponent ![2,0]) 1 * expand 3 (by decide) φ₁ +
      monomial (residueExponent ![1,0]) 1 * expand 3 (by decide) φ₂) r =
      monomial (wrapExponent r) 1 * cubeSlice ψ (predResidue r) - C s * cubeSlice ψ r := by
    intro r; rw [h, cubeSlice_node_mul]
  have e0 := sl 0
  have e11 := sl ![1,1]
  have e22 := sl ![2,2]
  have e20 := sl ![2,0]
  have e01 := sl ![0,1]
  have e12 := sl ![1,2]
  have e10 := sl ![1,0]
  have e21 := sl ![2,1]
  have e02 := sl ![0,2]
  simp only [cubeSlice_add] at e0 e11 e22 e20 e01 e12 e10 e21 e02
  rw [cubeSlice_expand, cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w0, p0, ← XX_eq] at e0
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w11, p11] at e11
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w22, p22] at e22
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_self,
    cubeSlice_mono_expand_ne _ (by decide), w20, p20, mono_single] at e20
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w01, p01, mono_single] at e01
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w12, p12] at e12
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_self, w10, p10, mono_single] at e10
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w21, p21] at e21
  rw [cubeSlice_expand_ne _ (by decide), cubeSlice_mono_expand_ne _ (by decide),
    cubeSlice_mono_expand_ne _ (by decide), w02, p02, mono_single] at e02
  simp only [monomial_zero_one, one_mul, zero_add, add_zero] at e0 e11 e22 e20 e01 e12 e10 e21 e02
  rw [seriesNodeEquation, map_pow]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e0 + C s * e11 + C s ^ 2 * e22
  · linear_combination MvPowerSeries.X 0 * e20 + C s * e01 + C s ^ 2 * e12
  · linear_combination MvPowerSeries.X 0 * e10 + C s * MvPowerSeries.X 0 * e21 + C s ^ 2 * e02


lemma X0_mul_cancel (χ : BivariateSeries R) (h : MvPowerSeries.X 0 * χ = 0) : χ = 0 := by
  ext d
  have hh := congrArg (coeff (d + Finsupp.single 0 1)) h
  rw [← mono_single, coeff_monomial_mul, if_pos le_add_self, one_mul, add_tsub_cancel_right,
    map_zero] at hh
  rw [hh, map_zero]

/-- `U` is a nonzerodivisor on the formal node `R[[U,V]]/(UV - t)` when `t` is
a nonzerodivisor of `R`. -/
theorem seriesU_mul_eq_zero {t : R} (ht : t ∈ nonZeroDivisors R) {x : SeriesNode t}
    (h : seriesU t * x = 0) : x = 0 := by
  obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [seriesU, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  obtain ⟨ψ, hψ⟩ := Ideal.mem_span_singleton'.mp h
  have hc : ∀ k : ℕ, coeff (Finsupp.single 1 k) ψ = 0 := by
    intro k
    have hh := congrArg (coeff (Finsupp.single 1 k)) hψ
    have hn1 : ¬ (Finsupp.single (0 : Fin 2) 1 ≤ Finsupp.single 1 k) := by
      intro hle; have := (Finsupp.le_def.mp hle) 0; simp at this
    have hn2 : ¬ (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≤ Finsupp.single 1 k) := by
      intro hle; have := (Finsupp.le_def.mp hle) 0; simp at this
    rw [seriesNodeEquation, mul_sub, map_sub, mul_comm ψ, XX_eq, coeff_monomial_mul, if_neg hn2,
      coeff_mul_C, ← mono_single, coeff_monomial_mul, if_neg hn1, zero_sub, neg_eq_zero] at hh
    exact (mem_nonZeroDivisors_iff.mp ht).2 _ hh
  let ψ' : BivariateSeries R := fun d => coeff (d + Finsupp.single 0 1) ψ
  have hψ' : ψ = MvPowerSeries.X 0 * ψ' := by
    ext d
    rw [← mono_single, coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]
      change coeff d ψ = coeff (d - Finsupp.single 0 1 + Finsupp.single 0 1) ψ
      rw [tsub_add_cancel_of_le hle]
    · have hd0 : d 0 = 0 := by
        by_contra hne
        exact hle (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne))
      have hd : d = Finsupp.single 1 (d 1) := by
        ext i; fin_cases i <;> simp [hd0]
      rw [hd, hc]
  have hcancel : MvPowerSeries.X 0 * (φ - ψ' * seriesNodeEquation t) = 0 := by
    rw [mul_sub, ← hψ, hψ']; ring
  rw [Ideal.Quotient.eq_zero_iff_mem, sub_eq_zero.mp (X0_mul_cancel _ hcancel)]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

lemma mk_X0_mul (t : R) (φ : BivariateSeries R) :
    seriesU t * Ideal.Quotient.mk (Ideal.span {seriesNodeEquation t}) φ =
      Ideal.Quotient.mk (Ideal.span {seriesNodeEquation t}) (MvPowerSeries.X 0 * φ) := by
  rw [seriesU, map_mul]

lemma res20 : monomial (residueExponent ![2,0]) (1:R) = (MvPowerSeries.X 0 : BivariateSeries R)^2 := by
  rw [MvPowerSeries.X_pow_eq, show residueExponent (![2,0] : CubeResidue) = Finsupp.single 0 2 from by
    ext i; fin_cases i <;> simp [residueExponent]]
lemma res10 : monomial (residueExponent ![1,0]) (1:R) = (MvPowerSeries.X 0 : BivariateSeries R) := by
  rw [← mono_single, show residueExponent (![1,0] : CubeResidue) = Finsupp.single 0 1 from by
    ext i; fin_cases i <;> simp [residueExponent]]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **The completed cubic cover injects into the formal node**, for any ring in
which `s` is a nonzerodivisor, once the cube unit comes from the completed base.
No domain, normality or grading hypothesis on `SeriesNode s`. -/
theorem completedCoverMap_injective_of_nzd (s : R) (hs : s ∈ nonZeroDivisors R)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) : SeriesNode s)^3 =
      completedBaseMap s c) :
    Function.Injective
      (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg) := by
  rw [injective_iff_map_eq_zero]
  rcases subsingleton_or_nontrivial (SeriesNode (s^3)) with hB | hB
  · intro x _
    have h10 : (1 : CompletedCover s c) = 0 := by
      rw [← map_one (algebraMap (SeriesNode (s^3)) (CompletedCover s c)),
        Subsingleton.elim (1 : SeriesNode (s^3)) 0, map_zero]
    rw [← one_mul x, h10, zero_mul]
  have hs3 : s^3 ∈ nonZeroDivisors R := pow_mem hs 3
  have hroot : completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg
      (kummerRoot (SeriesNode (s^3)) 3 (seriesU (s^3)^2 * c)) =
      completedBaseMap s gamma * seriesU s ^ 2 := AdjoinRoot.lift_root _
  have hbase : ∀ b, completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg
      (algebraMap (SeriesNode (s^3)) (KummerAlgebra (SeriesNode (s^3)) 3 (seriesU (s^3)^2 * c)) b) =
        completedBaseMap s b := fun b =>
    completedCoverMap_base s c _ hg b
  intro x hx
  let basis := kummerBasis (SeriesNode (s^3)) 3 (seriesU (s^3)^2 * c) (by decide)
  have hsr := basis.sum_repr x
  rw [Fin.sum_univ_three] at hsr
  obtain ⟨b0, hb0⟩ : ∃ b, basis.repr x 0 = b := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b, basis.repr x 1 = b := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b, basis.repr x 2 = b := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g, (gamma : SeriesNode (s^3)) = g := ⟨_, rfl⟩
  rw [hb0, hb1, hb2] at hsr
  rw [hg0] at hroot
  have hsum : completedBaseMap s b0 + completedBaseMap s (b1 * g0) * seriesU s ^ 2 +
      completedBaseMap s (b2 * g0^2 * seriesU (s^3)) * seriesU s = 0 := by
    have hh := congrArg (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg) hsr
    rw [hx, map_add, map_add, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      map_mul, map_mul, map_mul, hbase, hbase, hbase] at hh
    simp only [basis, kummerBasis_apply, map_pow, hroot] at hh
    rw [map_mul, map_mul, map_mul, map_pow, completedBaseMap_U]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one] at hh
    linear_combination hh
  obtain ⟨φ0, hφ0⟩ := Ideal.Quotient.mk_surjective b0
  obtain ⟨φ1, hφ1⟩ := Ideal.Quotient.mk_surjective (b1 * g0)
  obtain ⟨φ2, hφ2⟩ := Ideal.Quotient.mk_surjective (b2 * g0^2 * seriesU (s^3))
  have hmk : Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s})
      (expand 3 (by decide) φ0 + monomial (residueExponent ![2,0]) 1 * expand 3 (by decide) φ1 +
        monomial (residueExponent ![1,0]) 1 * expand 3 (by decide) φ2) =
      completedBaseMap s b0 + seriesU s ^ 2 * completedBaseMap s (b1 * g0) +
        seriesU s * completedBaseMap s (b2 * g0^2 * seriesU (s^3)) := by
    rw [map_add, map_add, map_mul, map_mul, res20, res10, map_pow,
      ← completedBaseMap_mk, ← completedBaseMap_mk, ← completedBaseMap_mk, hφ0, hφ1, hφ2]
    rfl
  have hmem : expand 3 (by decide) φ0 + monomial (residueExponent ![2,0]) 1 * expand 3 (by decide) φ1 +
      monomial (residueExponent ![1,0]) 1 * expand 3 (by decide) φ2 ∈
      Ideal.span {seriesNodeEquation s} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmk]
    linear_combination hsum
  obtain ⟨ψ, hψ⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨k0, k1, k2⟩ := cover_slice_key s φ0 φ1 φ2 ψ (by rw [← hψ, mul_comm])
  have hI : ∀ χ, Ideal.Quotient.mk (Ideal.span {seriesNodeEquation (s^3)})
      (seriesNodeEquation (s^3) * χ) = 0 := fun χ =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have e0 : b0 = 0 := by rw [← hφ0, k0, hI]
  have q1 : seriesU (s^3) * (b1 * g0) = 0 := by
    rw [← hφ1, mk_X0_mul, k1]; exact hI _
  have e1 : b1 * g0 = 0 := seriesU_mul_eq_zero (t := s^3) hs3 q1
  have q2 : seriesU (s^3) * (b2 * g0^2 * seriesU (s^3)) = 0 := by
    rw [← hφ2, mk_X0_mul, k2]; exact hI _
  have e2 : b2 * g0^2 * seriesU (s^3) = 0 := seriesU_mul_eq_zero (t := s^3) hs3 q2
  have e1' : b1 = 0 := by
    rw [← hg0] at e1; exact (Units.mul_left_eq_zero gamma).mp e1
  have e2' : b2 = 0 := by
    have h2 : b2 * g0^2 = 0 := seriesU_mul_eq_zero (t := s^3) hs3 (by rw [mul_comm]; exact e2)
    rw [← hg0, ← Units.val_pow_eq_pow_val] at h2
    exact (Units.mul_left_eq_zero (gamma^2)).mp h2
  apply basis.repr.injective
  ext i
  fin_cases i
  · simpa [hb0] using e0
  · simpa [hb1] using e1'
  · simpa [hb2] using e2'

end ArithCoh.Parshin.LooseEnds
