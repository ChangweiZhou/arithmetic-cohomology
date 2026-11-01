module

public import RequestProject.Jorgenson.ForwardSphereSpectrum
public import RequestProject.Jorgenson.ForwardJorgensonGenusZero
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.LinearAlgebra.Trace

/-!
# The spinor spectrum of the round sphere

Concrete model. The angular momentum operators `Ωₐ = (x × ∇)ₐ` (`Lₐ = −iΩₐ`) are first-order
differential operators tangent to `S²`. They preserve the harmonic polynomials `H l`. On
spinor fields `ℂ² ⊗ (ℂ ⊗ H l)` (`Spinor l`) the spin–orbit operator is
`T = σ·L = −i ∑ σₐ ⊗ Ωₐ` (`Tso`), and the model Dirac operator of the round `S²` is
`K = σ·L + 1` (`DiracK`). This is the operator `−σ_r(σ·∇)r + …` of the classical separation of
variables (the "K-operator" of the Dirac equation in a central field).

* Polynomial identities (`Om_comm01/12/20`, `Om_sq`, `lap_Om`): `[Ω₀,Ω₁] = −Ω₂` (cyclic),
  `∑ Ωₐ² = r²Δ − E² − E`, and `[Δ, Ωₐ] = 0`. Hence `∑ Ωₐ² = −l(l+1)` on `H l` (`Om_sq_H`).
* `Tso_sq`: `T² + T = l(l+1)` on `Spinor l`, from `σₐσ_b = δ_ab + iε_abc σ_c`.
* `trace_Tso`: `tr T = 0` (the Pauli matrices are traceless).
* So `Spinor l = Eplus l ⊕ Eminus l`, with `T = l` on `Eplus` and `T = −(l+1)` on `Eminus`.
  The trace forces `dim Eplus l = 2(l+1)` (`finrank_Eplus`) and `dim Eminus l = 2l`
  (`finrank_Eminus`).
* `K` has eigenvalue `+(k+1)` on `Eplus k` and `−(k+1)` on `Eminus (k+1)`, each of
  multiplicity `2(k+1)`, and no kernel (`DiracK_injective`). `dirac_spectral_table`:
  `K²` has eigenvalue `(k+1)² = sphereDiracSqEigenvalue k` with multiplicity
  `4(k+1) = sphereDiracSqMultiplicity k`. `spinor_spectral_table`: the chiral half
  (`S = O(-1)`) has multiplicity `2(k+1) = dim Eplus k`, as in `sphereSpinorModeTerm`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace ArithCoh.Jorgenson.ForwardSphere.Spectrum

/-! ### Commuting partial derivatives -/

theorem pderiv_comm (i j : Fin 3) (p : Poly3) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext d
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  by_cases h : i = j
  · subst h; rfl
  · simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
    rw [add_right_comm d]
    ring

theorem pderiv_comm10 (p : Poly3) : pderiv 1 (pderiv 0 p) = pderiv 0 (pderiv 1 p) :=
  pderiv_comm 1 0 p
theorem pderiv_comm20 (p : Poly3) : pderiv 2 (pderiv 0 p) = pderiv 0 (pderiv 2 p) :=
  pderiv_comm 2 0 p
theorem pderiv_comm21 (p : Poly3) : pderiv 2 (pderiv 1 p) = pderiv 1 (pderiv 2 p) :=
  pderiv_comm 2 1 p

/-! ### The angular momentum operators `Ωₐ = (x × ∇)ₐ` -/

/-- `Ω₀ = x₁∂₂ − x₂∂₁`, `Ω₁ = x₂∂₀ − x₀∂₂`, `Ω₂ = x₀∂₁ − x₁∂₀` (so `Lₐ = −i Ωₐ`). -/
def Om : Fin 3 → Poly3 → Poly3
  | 0 => fun p => X 1 * pderiv 2 p - X 2 * pderiv 1 p
  | 1 => fun p => X 2 * pderiv 0 p - X 0 * pderiv 2 p
  | 2 => fun p => X 0 * pderiv 1 p - X 1 * pderiv 0 p

theorem Om0 (p : Poly3) : Om 0 p = X 1 * pderiv 2 p - X 2 * pderiv 1 p := rfl
theorem Om1 (p : Poly3) : Om 1 p = X 2 * pderiv 0 p - X 0 * pderiv 2 p := rfl
theorem Om2 (p : Poly3) : Om 2 p = X 0 * pderiv 1 p - X 1 * pderiv 0 p := rfl

/-- Simp set expanding derivatives of products and of coordinates. -/
theorem lap3 (p : Poly3) :
    lap p = pderiv 0 (pderiv 0 p) + pderiv 1 (pderiv 1 p) + pderiv 2 (pderiv 2 p) := by
  rw [lap_apply, Fin.sum_univ_three]

theorem lap_Om (a : Fin 3) (p : Poly3) : lap (Om a p) = Om a (lap p) := by
  fin_cases a <;>
  simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Om0, Om1, Om2, lap3, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    if_true, if_false, pderiv_comm10, pderiv_comm20, pderiv_comm21, map_zero, pderiv_one] <;> ring

theorem Om_comm01 (p : Poly3) : Om 0 (Om 1 p) - Om 1 (Om 0 p) = -Om 2 p := by
  simp only [Om0, Om1, Om2, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false, pderiv_comm10, pderiv_comm20,
    pderiv_comm21]
  ring

theorem Om_comm12 (p : Poly3) : Om 1 (Om 2 p) - Om 2 (Om 1 p) = -Om 0 p := by
  simp only [Om0, Om1, Om2, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false, pderiv_comm10, pderiv_comm20,
    pderiv_comm21]
  ring

theorem Om_comm20 (p : Poly3) : Om 2 (Om 0 p) - Om 0 (Om 2 p) = -Om 1 p := by
  simp only [Om0, Om1, Om2, map_sub, Derivation.leibniz, smul_eq_mul, pderiv_X,
    Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false, pderiv_comm10, pderiv_comm20,
    pderiv_comm21]
  ring

/-- The Euler operator `E = ∑ xᵢ ∂ᵢ`. -/
def Eu (p : Poly3) : Poly3 := X 0 * pderiv 0 p + X 1 * pderiv 1 p + X 2 * pderiv 2 p

/-- `∑ Ωₐ² = |x|² Δ − E² − E` (i.e. `L² = E(E+1) − r²Δ`). -/
theorem Om_sq (p : Poly3) :
    Om 0 (Om 0 p) + Om 1 (Om 1 p) + Om 2 (Om 2 p) = r2 * lap p - Eu (Eu p) - Eu p := by
  simp only [Om0, Om1, Om2, Eu, r2, Fin.sum_univ_three, lap3, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, Fin.isValue, Fin.reduceEq,
    if_true, if_false, pderiv_comm10, pderiv_comm20, pderiv_comm21]
  ring

/-! ### `Ωₐ` on the harmonic polynomials `H l` -/

theorem pderiv_eq_zero_of_mem_P0 {p : Poly3} (hp : p ∈ P 0) (i : Fin 3) : pderiv i p = 0 := by
  rw [mem_P] at hp
  ext d
  rw [coeff_pderiv, coeff_zero]
  by_contra h
  have := hp _ (right_ne_zero_of_mul h)
  rw [mdeg_add, mdeg_single] at this
  omega

theorem Om_mem_P (a : Fin 3) {n : ℕ} {p : Poly3} (hp : p ∈ P n) : Om a p ∈ P n := by
  cases n with
  | zero =>
    have h0 := pderiv_eq_zero_of_mem_P0 hp
    fin_cases a <;> simp [Om0, Om1, Om2, h0]
  | succ m =>
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Om0, Om1, Om2] <;>
      exact Submodule.sub_mem _ (X_mul_mem_P (pderiv_mem_P hp _) _)
        (X_mul_mem_P (pderiv_mem_P hp _) _)

theorem Om_zero (a : Fin 3) : Om a 0 = 0 := by fin_cases a <;> simp [Om0, Om1, Om2]

theorem Om_mem_H (a : Fin 3) {l : ℕ} {h : Poly3} (hh : h ∈ H l) : Om a h ∈ H l :=
  ⟨Om_mem_P a (mem_H.mp hh).1, by
    show lap (Om a h) = 0
    rw [lap_Om, (mem_H.mp hh).2, Om_zero]⟩

/-- `Ωₐ` as a linear map. -/
def OmL (a : Fin 3) : Poly3 →ₗ[ℝ] Poly3 where
  toFun := Om a
  map_add' p q := by fin_cases a <;> simp [Om0, Om1, Om2] <;> ring
  map_smul' c p := by
    fin_cases a <;> simp [Om0, Om1, Om2, MvPolynomial.smul_eq_C_mul] <;> ring

theorem Eu_eq (p : Poly3) : Eu p = ∑ i : Fin 3, X i * pderiv i p := by
  rw [Eu, Fin.sum_univ_three]

/-- On `H l`: `∑ Ωₐ² = −l(l+1)`. -/
theorem Om_sq_H {l : ℕ} {h : Poly3} (hh : h ∈ H l) :
    Om 0 (Om 0 h) + Om 1 (Om 1 h) + Om 2 (Om 2 h) = (-((l : ℝ) * (l + 1))) • h := by
  have he : Eu h = (l : ℝ) • h := by rw [Eu_eq]; exact euler (mem_H.mp hh).1
  have he2 : Eu ((l : ℝ) • h) = (l : ℝ) • Eu h := by
    rw [Eu, Eu, (pderiv 0).map_smul, (pderiv 1).map_smul, (pderiv 2).map_smul, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, smul_add, smul_add]
  rw [Om_sq, (mem_H.mp hh).2, mul_zero, he, he2, he, smul_smul]
  rw [zero_sub, ← neg_add', ← add_smul, ← neg_smul]
  congr 1; ring

/-- The restriction `Aₐ : H l → H l` of `Ωₐ`. -/
def Arest (l : ℕ) (a : Fin 3) : H l →ₗ[ℝ] H l :=
  (OmL a).restrict fun _ hh => Om_mem_H a hh

theorem Arest_apply (l : ℕ) (a : Fin 3) (h : H l) : (Arest l a h : Poly3) = Om a h := rfl

theorem Arest_sq (l : ℕ) :
    Arest l 0 ∘ₗ Arest l 0 + Arest l 1 ∘ₗ Arest l 1 + Arest l 2 ∘ₗ Arest l 2 =
      (-((l : ℝ) * (l + 1))) • LinearMap.id := by
  refine LinearMap.ext fun h => Subtype.ext ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.coe_add, Submodule.coe_smul, Arest_apply]
  exact Om_sq_H h.2

theorem Arest_comm01 (l : ℕ) :
    Arest l 0 ∘ₗ Arest l 1 - Arest l 1 ∘ₗ Arest l 0 = -Arest l 2 := by
  refine LinearMap.ext fun h => Subtype.ext ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_sub,
    Submodule.coe_neg, Arest_apply]
  exact Om_comm01 h

theorem Arest_comm12 (l : ℕ) :
    Arest l 1 ∘ₗ Arest l 2 - Arest l 2 ∘ₗ Arest l 1 = -Arest l 0 := by
  refine LinearMap.ext fun h => Subtype.ext ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_sub,
    Submodule.coe_neg, Arest_apply]
  exact Om_comm12 h

theorem Arest_comm20 (l : ℕ) :
    Arest l 2 ∘ₗ Arest l 0 - Arest l 0 ∘ₗ Arest l 2 = -Arest l 1 := by
  refine LinearMap.ext fun h => Subtype.ext ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, Submodule.coe_sub,
    Submodule.coe_neg, Arest_apply]
  exact Om_comm20 h

/-! ### Complexification and the spin–orbit operator `T = σ·L` on `ℂ² ⊗ H l` -/

/-- The complex spherical harmonics of degree `l`: `ℂ ⊗_ℝ H l`. -/
abbrev HC (l : ℕ) := TensorProduct ℝ ℂ (H l)

theorem finrank_HC (l : ℕ) : Module.finrank ℂ (HC l) = 2 * l + 1 := by
  rw [Module.finrank_baseChange, finrank_H]

/-- `Ωₐ` on `ℂ ⊗ H l`. -/
abbrev AC (l : ℕ) (a : Fin 3) : HC l →ₗ[ℂ] HC l := (Arest l a).baseChange ℂ

theorem AC_sq (l : ℕ) (u : HC l) :
    AC l 0 (AC l 0 u) + AC l 1 (AC l 1 u) + AC l 2 (AC l 2 u) =
      (-((l : ℂ) * (l + 1))) • u := by
  have h := congrArg (fun F : H l →ₗ[ℝ] H l => F.baseChange ℂ u) (Arest_sq l)
  simp only [LinearMap.baseChange_add, LinearMap.baseChange_comp, LinearMap.baseChange_smul,
    LinearMap.baseChange_id, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at h
  rw [h, ← algebraMap_smul ℂ (-((l : ℝ) * (l + 1))) u]
  congr 1
  simp

theorem AC_comm01 (l : ℕ) (u : HC l) :
    AC l 0 (AC l 1 u) - AC l 1 (AC l 0 u) = -AC l 2 u := by
  have h := congrArg (fun F : H l →ₗ[ℝ] H l => F.baseChange ℂ u) (Arest_comm01 l)
  simpa only [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_neg,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] using h

theorem AC_comm12 (l : ℕ) (u : HC l) :
    AC l 1 (AC l 2 u) - AC l 2 (AC l 1 u) = -AC l 0 u := by
  have h := congrArg (fun F : H l →ₗ[ℝ] H l => F.baseChange ℂ u) (Arest_comm12 l)
  simpa only [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_neg,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] using h

theorem AC_comm20 (l : ℕ) (u : HC l) :
    AC l 2 (AC l 0 u) - AC l 0 (AC l 2 u) = -AC l 1 u := by
  have h := congrArg (fun F : H l →ₗ[ℝ] H l => F.baseChange ℂ u) (Arest_comm20 l)
  simpa only [LinearMap.baseChange_sub, LinearMap.baseChange_comp, LinearMap.baseChange_neg,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply] using h

/-- Spinor fields of orbital degree `l`: `ℂ² ⊗ (ℂ ⊗ H l) = HC l × HC l`. -/
abbrev Spinor (l : ℕ) := HC l × HC l

theorem finrank_Spinor (l : ℕ) : Module.finrank ℂ (Spinor l) = 2 * (2 * l + 1) := by
  rw [Module.finrank_prod, finrank_HC]; ring

/-- **The spin–orbit operator** `T = σ·L = −i ∑ₐ σₐ ⊗ Ωₐ` with the Pauli matrices
`σ₀ = [[0,1],[1,0]]`, `σ₁ = [[0,−i],[i,0]]`, `σ₂ = [[1,0],[0,−1]]`:
`T(u, v) = (−iΩ₂u + (−iΩ₀ − Ω₁)v, (−iΩ₀ + Ω₁)u + iΩ₂v)`. -/
def Tso (l : ℕ) : Spinor l →ₗ[ℂ] Spinor l :=
  LinearMap.prodMap ((-Complex.I) • AC l 2) (Complex.I • AC l 2) +
    LinearMap.inl ℂ (HC l) (HC l) ∘ₗ ((-Complex.I) • AC l 0 - AC l 1) ∘ₗ
      LinearMap.snd ℂ (HC l) (HC l) +
    LinearMap.inr ℂ (HC l) (HC l) ∘ₗ ((-Complex.I) • AC l 0 + AC l 1) ∘ₗ
      LinearMap.fst ℂ (HC l) (HC l)

theorem Tso_apply (l : ℕ) (u v : HC l) :
    Tso l (u, v) = ((-Complex.I) • AC l 2 u + ((-Complex.I) • AC l 0 v - AC l 1 v),
      Complex.I • AC l 2 v + ((-Complex.I) • AC l 0 u + AC l 1 u)) := by
  simp [Tso]

/-- `(σ·L)² = L² − σ·L`, i.e. `T² + T = l(l+1)` on `ℂ² ⊗ H l`. -/
theorem Tso_sq (l : ℕ) (w : Spinor l) :
    Tso l (Tso l w) + Tso l w = ((l : ℂ) * (l + 1)) • w := by
  obtain ⟨u, v⟩ := w
  have Su := AC_sq l u
  have Sv := AC_sq l v
  have Pu := AC_comm01 l u
  have Pv := AC_comm01 l v
  have Qu := AC_comm12 l u
  have Qv := AC_comm12 l v
  have Ru := AC_comm20 l u
  have Rv := AC_comm20 l v
  rw [Tso_apply, Tso_apply]
  simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul, neg_mul, mul_neg,
    neg_neg, Complex.I_mul_I, Prod.mk_add_mk, Prod.smul_mk]
  ext
  · simp only
    linear_combination (norm := module) (-1 : ℂ) • Su + (-Complex.I) • Pu + (-1 : ℂ) • Rv +
      (-Complex.I) • Qv
  · simp only
    linear_combination (norm := module) (-1 : ℂ) • Sv + Complex.I • Pv + (1 : ℂ) • Ru +
      (-Complex.I) • Qu

/-! ### Trace and eigenspace dimensions -/

/-- `tr(σ·L) = 0` since the Pauli matrices are traceless. -/
theorem trace_Tso (l : ℕ) : LinearMap.trace ℂ (Spinor l) (Tso l) = 0 := by
  have hoff : ∀ (B : HC l →ₗ[ℂ] HC l),
      LinearMap.trace ℂ (Spinor l) (LinearMap.inl ℂ (HC l) (HC l) ∘ₗ B ∘ₗ
        LinearMap.snd ℂ (HC l) (HC l)) = 0 := by
    intro B
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.snd_comp_inl,
      LinearMap.comp_zero, map_zero]
  have hoff' : ∀ (B : HC l →ₗ[ℂ] HC l),
      LinearMap.trace ℂ (Spinor l) (LinearMap.inr ℂ (HC l) (HC l) ∘ₗ B ∘ₗ
        LinearMap.fst ℂ (HC l) (HC l)) = 0 := by
    intro B
    rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.fst_comp_inr,
      LinearMap.comp_zero, map_zero]
  rw [Tso, map_add, map_add, hoff, hoff', LinearMap.trace_prodMap', map_smul, map_smul]
  simp only [smul_eq_mul, add_zero]
  ring

/-- The `j = l + 1/2` eigenspace `ker(σ·L − l)`. -/
def Eplus (l : ℕ) : Submodule ℂ (Spinor l) :=
  LinearMap.ker (Tso l - (l : ℂ) • LinearMap.id)

/-- The `j = l − 1/2` eigenspace `ker(σ·L + l + 1)`. -/
def Eminus (l : ℕ) : Submodule ℂ (Spinor l) :=
  LinearMap.ker (Tso l + ((l : ℂ) + 1) • LinearMap.id)

theorem mem_Eplus {l : ℕ} {w : Spinor l} : w ∈ Eplus l ↔ Tso l w = (l : ℂ) • w := by
  simp [Eplus, sub_eq_zero]

theorem mem_Eminus {l : ℕ} {w : Spinor l} :
    w ∈ Eminus l ↔ Tso l w = -(((l : ℂ) + 1) • w) := by
  simp [Eminus, add_eq_zero_iff_eq_neg]

/-- The spectral projection onto `Eplus`. -/
def Pplus (l : ℕ) : Spinor l →ₗ[ℂ] Spinor l :=
  ((2 * (l : ℂ) + 1)⁻¹) • (Tso l + ((l : ℂ) + 1) • LinearMap.id)

theorem two_l_add_one_ne (l : ℕ) : (2 * (l : ℂ) + 1) ≠ 0 := by
  have : (2 * (l : ℂ) + 1) = ((2 * l + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this]; exact Nat.cast_ne_zero.mpr (by omega)

theorem isProj_Pplus (l : ℕ) : LinearMap.IsProj (Eplus l) (Pplus l) := by
  have hc := two_l_add_one_ne l
  constructor
  · intro w
    rw [mem_Eplus]
    have h := Tso_sq l w
    simp only [Pplus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul,
      map_add]
    rw [show Tso l (Tso l w) = ((l : ℂ) * (l + 1)) • w - Tso l w from eq_sub_of_add_eq h]
    module
  · intro w hw
    rw [mem_Eplus] at hw
    simp only [Pplus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hw]
    rw [← add_smul, smul_smul]
    rw [show (2 * (l : ℂ) + 1)⁻¹ * ((l : ℂ) + ((l : ℂ) + 1)) = 1 by field_simp; ring, one_smul]

theorem range_Pplus (l : ℕ) : LinearMap.range (Pplus l) = Eplus l := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩; exact (isProj_Pplus l).map_mem w
  · intro w hw; exact ⟨w, (isProj_Pplus l).map_id w hw⟩

theorem ker_Pplus (l : ℕ) : LinearMap.ker (Pplus l) = Eminus l := by
  ext w
  have hc := inv_ne_zero (two_l_add_one_ne l)
  simp only [LinearMap.mem_ker, Pplus, LinearMap.smul_apply, smul_eq_zero, hc, false_or]
  rfl

theorem Tso_eq_Pplus (l : ℕ) :
    Tso l = (2 * (l : ℂ) + 1) • Pplus l - ((l : ℂ) + 1) • LinearMap.id := by
  have hc := two_l_add_one_ne l
  rw [Pplus, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel_right]

/-- **Dimension of the `j = l + 1/2` eigenspace: `2(l+1)`.** -/
theorem finrank_Eplus (l : ℕ) : Module.finrank ℂ (Eplus l) = 2 * (l + 1) := by
  have htr := trace_Tso l
  rw [Tso_eq_Pplus, map_sub, map_smul, map_smul, (isProj_Pplus l).trace, LinearMap.trace_id,
    finrank_Spinor] at htr
  simp only [smul_eq_mul] at htr
  have h : ((2 * l + 1) * Module.finrank ℂ (Eplus l) : ℕ) = ((l + 1) * (2 * (2 * l + 1)) : ℕ) := by
    have : ((2 * l + 1) * Module.finrank ℂ (Eplus l) : ℂ) =
        ((l + 1) * (2 * (2 * l + 1)) : ℂ) := by
      push_cast at htr ⊢; linear_combination htr
    exact_mod_cast this
  have h2 : (2 * l + 1) * Module.finrank ℂ (Eplus l) = (2 * l + 1) * (2 * (l + 1)) := by
    rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by omega) h2

/-- **Dimension of the `j = l − 1/2` eigenspace: `2l`.** -/
theorem finrank_Eminus (l : ℕ) : Module.finrank ℂ (Eminus l) = 2 * l := by
  have h := LinearMap.finrank_range_add_finrank_ker (Pplus l)
  rw [range_Pplus, ker_Pplus, finrank_Eplus, finrank_Spinor] at h
  omega

theorem Eplus_sup_Eminus (l : ℕ) : Eplus l ⊔ Eminus l = ⊤ := by
  rw [← ker_Pplus]
  exact (isProj_Pplus l).isCompl.sup_eq_top

/-! ### The Dirac model `K = σ·L + 1` and the spin spectral table -/

/-- The model Dirac operator `K = σ·L + 1` on `ℂ² ⊗ H l`. -/
def DiracK (l : ℕ) : Spinor l →ₗ[ℂ] Spinor l := Tso l + LinearMap.id

theorem DiracK_Eplus {l : ℕ} {w : Spinor l} (hw : w ∈ Eplus l) :
    DiracK l w = ((l : ℂ) + 1) • w := by
  rw [mem_Eplus] at hw
  simp only [DiracK, LinearMap.add_apply, LinearMap.id_apply, hw, add_smul, one_smul]

theorem DiracK_Eminus {l : ℕ} {w : Spinor l} (hw : w ∈ Eminus l) :
    DiracK l w = -((l : ℂ) • w) := by
  rw [mem_Eminus] at hw
  simp only [DiracK, LinearMap.add_apply, LinearMap.id_apply, hw, add_smul, one_smul]
  abel

/-- `K` has no kernel. -/
theorem DiracK_injective (l : ℕ) : Function.Injective (DiracK l) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro w hw
  rw [LinearMap.mem_ker] at hw
  have hT : Tso l w = -w := by
    simp only [DiracK, LinearMap.add_apply, LinearMap.id_apply] at hw
    exact eq_neg_of_add_eq_zero_left hw
  rw [Submodule.mem_bot]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hmem : w ∈ Eminus 0 := by rw [mem_Eminus]; simpa using hT
    have hbot : Eminus 0 = ⊥ := Submodule.finrank_eq_zero.mp (by rw [finrank_Eminus])
    rw [hbot] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  · have h := Tso_sq l w
    rw [hT, map_neg, hT, neg_neg, add_neg_cancel] at h
    have hc : ((l : ℂ) * (l + 1)) ≠ 0 := by
      have : ((l : ℂ) * (l + 1)) = ((l * (l + 1) : ℕ) : ℂ) := by push_cast; ring
      rw [this]; exact Nat.cast_ne_zero.mpr (by positivity)
    exact (smul_eq_zero.mp h.symm).resolve_left hc

/-- **The Dirac spectrum**: `K` has eigenvalue `+(k+1)` on `Eplus k` and `−(k+1)` on
`Eminus (k+1)`, each of dimension `2(k+1)`; so `K²` has eigenvalue `(k+1)²` with multiplicity
`4(k+1)`, which is the table `sphereDiracSqEigenvalue`/`sphereDiracSqMultiplicity` of
`ForwardSphereSpinZetaCore`. -/
theorem dirac_spectral_table (k : ℕ) :
    sphereDiracSqMultiplicity k =
        Module.finrank ℂ (Eplus k) + Module.finrank ℂ (Eminus (k + 1)) ∧
      Module.finrank ℂ (Eplus k) = 2 * (k + 1) ∧
      Module.finrank ℂ (Eminus (k + 1)) = 2 * (k + 1) ∧
      (∀ w ∈ Eplus k, DiracK k w = ((k : ℂ) + 1) • w) ∧
      (∀ w ∈ Eminus (k + 1), DiracK (k + 1) w = -(((k : ℂ) + 1) • w)) ∧
      (∀ w ∈ Eplus k, DiracK k (DiracK k w) = ((sphereDiracSqEigenvalue k : ℝ) : ℂ) • w) ∧
      (∀ w ∈ Eminus (k + 1),
        DiracK (k + 1) (DiracK (k + 1) w) = ((sphereDiracSqEigenvalue k : ℝ) : ℂ) • w) := by
  refine ⟨?_, finrank_Eplus k, finrank_Eminus (k + 1), fun w hw => DiracK_Eplus hw,
    fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [finrank_Eplus, finrank_Eminus, sphereDiracSqMultiplicity]; ring
  · rw [DiracK_Eminus hw]; push_cast; rfl
  · rw [DiracK_Eplus hw, map_smul, DiracK_Eplus hw, smul_smul, sphereDiracSqEigenvalue]
    push_cast; ring_nf
  · rw [DiracK_Eminus hw, map_neg, map_smul, DiracK_Eminus hw, smul_neg, neg_neg, smul_smul,
      sphereDiracSqEigenvalue]
    push_cast; ring_nf

/-- **The spinor table** for `S = O(-1)`: the chiral half `Δ_S = D²|_S` has eigenvalue
`(k+1)²` with multiplicity `2(k+1) = dim Eplus k`, which is the multiplicity in
`sphereSpinorModeTerm` (the mode `2(k+1)((k+1)²)^{-s}` of `ζ_S`). -/
theorem spinor_spectral_table (s : ℂ) (k : ℕ) :
    sphereSpinorModeTerm s k = (Module.finrank ℂ (Eplus k) : ℂ) *
      Complex.exp (-s * (Real.log (sphereDiracSqEigenvalue k) : ℂ)) ∧
      2 * sphereSpinorModeTerm s k = (sphereDiracSqMultiplicity k : ℂ) *
        Complex.exp (-s * (Real.log (sphereDiracSqEigenvalue k) : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [sphereSpinorModeTerm_multiplicity, finrank_Eplus]; push_cast; ring
  · rw [sphereSpinorModeTerm_multiplicity, sphereDiracSqMultiplicity]; push_cast; ring

end ArithCoh.Jorgenson.ForwardSphere.Spectrum
