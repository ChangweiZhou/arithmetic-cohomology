import FaltingsLambdaTheorem1

/-! # T1-ii on `X_σ`: the isometric shift `O(D) ≅ O(D − div f)` of an actual meromorphic `f`

Faltings 1984, Theorem 1 (ii) (p.396): an isometry `O(D) ≅ O(D')` of metrized line bundles induces
an isometry `λ(RΓ(O(D))) ≅ λ(RΓ(O(D')))`. `rr/FaltingsLambdaTheorem1.lean` proves this for an
abstract `ShiftIso`; here the `ShiftIso` is constructed from an actual meromorphic function.

**Meromorphic functions with `div f = N`** (`XSigmaUnit N`): `f ∈ L(−N)` (`div f ≥ N`) and
`f⁻¹ ∈ L(N)` (`div f⁻¹ ≥ −N`) with `f · f⁻¹ = 1` off `supp N` (MDol's chart-coefficient spaces;
the values at `supp` are normalized to `0`, so the inverse is a separate field).

**Multiplication maps** (renormalized by `complexFibreRRNormalize`, i.e. the removable
singularities at the finitely many points of `supp E ∪ supp D ∪ supp D'` are filled and the values
on `supp D'` are put to `0`):
* `xSigmaMulL E D D' hle f : L(D) →ₗ L(D')` for `f ∈ L(E)`, `D + E ≤ D'`;
* `xSigmaMulΩ E D D' hle f : Ω(D) →ₗ Ω(D')` for `f ∈ L(E)`, `D' ≤ D − E`;
* `xSigmaMulL_comp`, `xSigmaMulΩ_comp`: multiplication by `f` then by `f⁻¹` is the identity.

**The shift** `XSigmaUnit.shiftIso u hiso : ShiftIso (xSigmaInsertionData G) N` (`L(D) ≅ L(D − N)` by
`f`, `Ω(D) ≅ Ω(D − N)` by `f⁻¹`), with the leading coefficient `a P = germCoeff (N P) (f at P)`
(`lead_comm`, `res_comm` from `germCoeff_mul`, `a P · a⁻¹ P = 1`), the inclusions commuting by ext
off a finite set, and `κ_comm` from the hypothesis **`XSigmaUnit.IsGreenIsometry G u`**:
`‖a P‖ = κ_G(N, P) = ‖dz‖_G(P)^{−N(P)} · Π_{y ≠ P} G(y, P)^{N(y)}` at every `P`, i.e. `f` is an
isometry `O(N) ≅ O` on every fibre (the leading-term form of `|f| = Π_y G(y, ·)^{N(y)}`, Green's
expansion `log |f| = Σ N_y log G(y, ·)` with the constant normalized to `0`). The multiplicativity
`κ(A + B, P) = κ(A, P) κ(B, P)` is `xSigmaFibreWeight_add`. For `G = G_A` the leading-term form
follows from the global form **`XSigmaUnit.IsGreenNorm`** (`‖f‖ = Π_y G(y, ·)^{N(y)}` off `supp N`):
**`xSigmaUnit_isGreenIsometry_of_greenNorm`** (limit `w → z(P)`, the residue metric as the limit of
`|w − z(P)|/G(P, ·)`, continuity of `G_A(y, ·)`).

Abstract helpers (any insertion data): `volFactor_of_finrank_zero`, `ShiftIso.ratio_of_finrank_zero`,
`ShiftIso.nu_ratio_const`, `ShiftIso.nu_eq_of_isIsometryAt`.

**T1-ii at `G_{μ_Ar}`**:
* **`xSigma_T1ii_ratio_const`** (unconditional): for every `f` and every Theorem-1 system `ν`, the
  defect of `λ(D) ≅ λ(D − div f)` is the same for all `D`; in particular
  `ν(E − div f)/ν(E)` is one constant `c_f` for all `E` with `L(E) = Ω(E) = 0`.
* **`xSigma_T1ii`**: if `div f = (ΣP − Q) − (ΣP' − Q')` for two divisors of degree `g − 1` in general
  position, and Abel's theorem holds in the form `XSigmaAbelPrincipal` (principal ⇒ equal point of
  `Pic_{g−1} ≅ Jac`; a named hypothesis, not available in the tree), then multiplication by `f`
  induces isometries `λ(RΓ(O(D))) ≅ λ(RΓ(O(D − div f)))` for **every** `D`;
  **`xSigma_T1ii_nu`**: `ν(E) = ν(E − div f)` whenever `L(E) = Ω(E) = 0`.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField Filter Set Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData
open scoped Topology

namespace ArithCoh.Theta.LambdaLine

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance faltingsLambdaT1iiTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-! ### Multiplication maps -/

open Classical in
/-- The points where a product `L(E) × L(D) → L(D')` has to be renormalized. -/
def mulSupp (E D D' : ComplexFibreAnalyticDivisor C σ) : Finset (ComplexRationalPoint C σ) :=
  E.support ∪ D.support ∪ D'.support

theorem not_mem_mulSupp_iff {E D D' : ComplexFibreAnalyticDivisor C σ}
    {q : ComplexRationalPoint C σ} : q ∉ mulSupp E D D' ↔ E q = 0 ∧ D q = 0 ∧ D' q = 0 := by
  classical
  simp only [mulSupp, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not, and_assoc]

theorem xSigmaMulL_mem (E D D' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, D q + E q ≤ D' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    complexFibreRRNormalize (hSmooth := hSmooth) (mulSupp E D D') D'
      (fun i z => f.val i z * g.val i z) ∈ complexFibreAnalyticLSubmodule C σ hSmooth D' := by
  refine complexFibreRRNormalize_memL _ D' (fun q hq => ?_) _ (fun i z hz hS => ?_)
    (fun i z hz _ => ?_) (fun i j z hz _ => ?_)
  · by_contra h
    exact hq (not_mem_mulSupp_iff.1 h).2.2
  · obtain ⟨h1, h2, -⟩ := not_mem_mulSupp_iff.1 hS
    exact (f.property.1 i z hz h1).mul (g.property.1 i z hz h2)
  · have hf := complexFibreRRL_meromorphicAt f hz
    have hg := complexFibreRRL_meromorphicAt g hz
    refine ⟨hf.mul hg, ?_⟩
    change _ ≤ meromorphicOrderAt (f.val i * g.val i) z
    rw [meromorphicOrderAt_mul hf hg]
    calc ((-D' ((φ i).symm z) : ℤ) : WithTop ℤ) ≤
          ((-E ((φ i).symm z) : ℤ) : WithTop ℤ) + ((-D ((φ i).symm z) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.2 (by linarith [hle ((φ i).symm z)])
      _ ≤ _ := add_le_add (complexFibreRRL_order_ge f hz) (complexFibreRRL_order_ge g hz)
  · change f.val i z * g.val i z = f.val j _ * g.val j _
    rw [f.property.2.2.1 i j z hz, g.property.2.2.1 i j z hz]

theorem xSigmaMulΩ_mem (E D D' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, D' q ≤ D q - E q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) :
    complexFibreRRNormalize (hSmooth := hSmooth) (mulSupp E D D') D'
      (fun i z => f.val i z * ω.val i z) ∈ complexFibreAnalyticOmegaSubmodule C σ hSmooth D' := by
  refine complexFibreRRNormalize_memOmega _ D' (fun q hq => ?_) _ (fun i z hz hS => ?_)
    (fun i z hz _ => ?_) (fun i j z hz _ => ?_)
  · by_contra h
    exact hq (not_mem_mulSupp_iff.1 h).2.2
  · obtain ⟨h1, h2, -⟩ := not_mem_mulSupp_iff.1 hS
    exact (f.property.1 i z hz h1).mul (ω.property.1 i z hz h2)
  · have hf := complexFibreRRL_meromorphicAt f hz
    have hg := complexFibreRROmega_meromorphicAt ω hz
    refine ⟨hf.mul hg, ?_⟩
    change _ ≤ meromorphicOrderAt (f.val i * ω.val i) z
    rw [meromorphicOrderAt_mul hf hg]
    calc ((D' ((φ i).symm z) : ℤ) : WithTop ℤ) ≤
          ((-E ((φ i).symm z) : ℤ) : WithTop ℤ) + ((D ((φ i).symm z) : ℤ) : WithTop ℤ) := by
          rw [← WithTop.coe_add]
          exact WithTop.coe_le_coe.2 (by linarith [hle ((φ i).symm z)])
      _ ≤ _ := add_le_add (complexFibreRRL_order_ge f hz) (complexFibreRROmega_order_ge ω hz)
  · change f.val i z * ω.val i z = f.val j _ * ω.val j _ * _
    rw [f.property.2.2.1 i j z hz, ω.property.2.2.1 i j z hz]
    ring

/-- The renormalized product `f · g ∈ L(D')`. -/
def xSigmaMulLFun (E D D' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, D q + E q ≤ D' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    complexFibreAnalyticLSubmodule C σ hSmooth D' :=
  ⟨_, xSigmaMulL_mem E D D' hle f g⟩

/-- The renormalized product `f · ω ∈ Ω(D')`. -/
def xSigmaMulΩFun (E D D' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, D' q ≤ D q - E q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth D' :=
  ⟨_, xSigmaMulΩ_mem E D D' hle f ω⟩

theorem xSigmaMulLFun_val {E D D' : ComplexFibreAnalyticDivisor C σ} (hle : ∀ q, D q + E q ≤ D' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∉ mulSupp E D D') :
    (xSigmaMulLFun E D D' hle f g).val i z = f.val i z * g.val i z :=
  complexFibreRRNormalize_of_not_mem _ _ (fun i z => f.val i z * g.val i z) hz hS

theorem xSigmaMulΩFun_val {E D D' : ComplexFibreAnalyticDivisor C σ} (hle : ∀ q, D' q ≤ D q - E q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∉ mulSupp E D D') :
    (xSigmaMulΩFun E D D' hle f ω).val i z = f.val i z * ω.val i z :=
  complexFibreRRNormalize_of_not_mem _ _ (fun i z => f.val i z * ω.val i z) hz hS

theorem xSigmaMulLFun_eventually {E D D' : ComplexFibreAnalyticDivisor C σ}
    (hle : ∀ q, D q + E q ≤ D' q) (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) {i : I} {z : ℂ} (hz : z ∈ (φ i).target) :
    (xSigmaMulLFun E D D' hle f g).val i =ᶠ[𝓝[≠] z] fun w => f.val i w * g.val i w :=
  complexFibreRRNormalize_eventually _ _ (fun i z => f.val i z * g.val i z) hz

theorem xSigmaMulΩFun_eventually {E D D' : ComplexFibreAnalyticDivisor C σ}
    (hle : ∀ q, D' q ≤ D q - E q) (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) :
    (xSigmaMulΩFun E D D' hle f ω).val i =ᶠ[𝓝[≠] z] fun w => f.val i w * ω.val i w :=
  complexFibreRRNormalize_eventually _ _ (fun i z => f.val i z * ω.val i z) hz

/-- **Multiplication by `f ∈ L(E)`**: `L(D) →ₗ L(D')` for `D + E ≤ D'`. -/
def xSigmaMulL (E D D' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, D q + E q ≤ D' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E) :
    complexFibreAnalyticLSubmodule C σ hSmooth D →ₗ[ℂ]
      complexFibreAnalyticLSubmodule C σ hSmooth D' where
  toFun := xSigmaMulLFun E D D' hle f
  map_add' g h := by
    apply complexFibreRRL_ext (mulSupp E D D')
    intro i z hz hS
    rw [xSigmaMulLFun_val hle f _ hz hS, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
      Submodule.coe_add, Pi.add_apply, Pi.add_apply, xSigmaMulLFun_val hle f _ hz hS,
      xSigmaMulLFun_val hle f _ hz hS, mul_add]
  map_smul' c g := by
    apply complexFibreRRL_ext (mulSupp E D D')
    intro i z hz hS
    rw [xSigmaMulLFun_val hle f _ hz hS, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      xSigmaMulLFun_val hle f _ hz hS, smul_eq_mul, smul_eq_mul]
    ring

/-- **Multiplication by `f ∈ L(E)`**: `Ω(D) →ₗ Ω(D')` for `D' ≤ D − E`. -/
def xSigmaMulΩ (E D D' : ComplexFibreAnalyticDivisor C σ) (hle : ∀ q, D' q ≤ D q - E q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth D →ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth D' where
  toFun := xSigmaMulΩFun E D D' hle f
  map_add' g h := by
    apply complexFibreRROmega_ext (mulSupp E D D')
    intro i z hz hS
    rw [xSigmaMulΩFun_val hle f _ hz hS, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
      Submodule.coe_add, Pi.add_apply, Pi.add_apply, xSigmaMulΩFun_val hle f _ hz hS,
      xSigmaMulΩFun_val hle f _ hz hS, mul_add]
  map_smul' c g := by
    apply complexFibreRROmega_ext (mulSupp E D D')
    intro i z hz hS
    rw [xSigmaMulΩFun_val hle f _ hz hS, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      RingHom.id_apply, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      xSigmaMulΩFun_val hle f _ hz hS, smul_eq_mul, smul_eq_mul]
    ring

theorem xSigmaMulL_val {E D D' : ComplexFibreAnalyticDivisor C σ} (hle : ∀ q, D q + E q ≤ D' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∉ mulSupp E D D') :
    (xSigmaMulL E D D' hle f g).val i z = f.val i z * g.val i z :=
  xSigmaMulLFun_val hle f g hz hS

theorem xSigmaMulΩ_val {E D D' : ComplexFibreAnalyticDivisor C σ} (hle : ∀ q, D' q ≤ D q - E q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∉ mulSupp E D D') :
    (xSigmaMulΩ E D D' hle f ω).val i z = f.val i z * ω.val i z :=
  xSigmaMulΩFun_val hle f ω hz hS

/-- Multiplication by `f` followed by multiplication by `f'` with `f f' = 1` is the identity. -/
theorem xSigmaMulL_comp {E E' D D' : ComplexFibreAnalyticDivisor C σ}
    (hle : ∀ q, D q + E q ≤ D' q) (hle' : ∀ q, D' q + E' q ≤ D q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (f' : complexFibreAnalyticLSubmodule C σ hSmooth E')
    (hinv : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → E ((φ i).symm z) = 0 →
      f'.val i z * f.val i z = 1)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaMulL E' D' D hle' f' (xSigmaMulL E D D' hle f g) = g := by
  classical
  apply complexFibreRRL_ext (mulSupp E D D' ∪ mulSupp E' D' D)
  intro i z hz hS
  rw [Finset.mem_union, not_or] at hS
  rw [xSigmaMulL_val hle' f' _ hz hS.2, xSigmaMulL_val hle f g hz hS.1, ← mul_assoc,
    hinv i z hz (not_mem_mulSupp_iff.1 hS.1).1, one_mul]

theorem xSigmaMulΩ_comp {E E' D D' : ComplexFibreAnalyticDivisor C σ}
    (hle : ∀ q, D' q ≤ D q - E q) (hle' : ∀ q, D q ≤ D' q - E' q)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth E)
    (f' : complexFibreAnalyticLSubmodule C σ hSmooth E')
    (hinv : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → E ((φ i).symm z) = 0 →
      f'.val i z * f.val i z = 1)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) :
    xSigmaMulΩ E' D' D hle' f' (xSigmaMulΩ E D D' hle f ω) = ω := by
  classical
  apply complexFibreRROmega_ext (mulSupp E D D' ∪ mulSupp E' D' D)
  intro i z hz hS
  rw [Finset.mem_union, not_or] at hS
  rw [xSigmaMulΩ_val hle' f' _ hz hS.2, xSigmaMulΩ_val hle f ω hz hS.1, ← mul_assoc,
    hinv i z hz (not_mem_mulSupp_iff.1 hS.1).1, one_mul]

/-! ### The fibre weights are multiplicative -/

section Weight

variable (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

include hG hR in
/-- **`κ(A + B, P) = κ(A, P) · κ(B, P)`**: the canonical admissible metric of `O(A + B)` is the
tensor product of those of `O(A)` and `O(B)`. -/
theorem xSigmaFibreWeight_add (A B : ComplexFibreAnalyticDivisor C σ)
    (P : ComplexRationalPoint C σ) :
    xSigmaFibreWeight (hSmooth := hSmooth) G (A + B) P =
      xSigmaFibreWeight (hSmooth := hSmooth) G A P *
        xSigmaFibreWeight (hSmooth := hSmooth) G B P := by
  classical
  have hAB : (A + B).support ⊆ A.support ∪ B.support := Finsupp.support_add
  rw [xSigmaFibreWeight_eq_of_subset G hAB P,
    xSigmaFibreWeight_eq_of_subset G (Finset.subset_union_left (s₂ := B.support)) P,
    xSigmaFibreWeight_eq_of_subset G (Finset.subset_union_right (s₁ := A.support)) P]
  have hprod : ∏ y ∈ (A.support ∪ B.support).erase P, G y P ^ ((A + B) y) =
      (∏ y ∈ (A.support ∪ B.support).erase P, G y P ^ (A y)) *
        ∏ y ∈ (A.support ∪ B.support).erase P, G y P ^ (B y) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun y hy => ?_
    rw [Finsupp.add_apply, zpow_add₀ (hG y P (Finset.mem_erase.1 hy).1.symm).ne']
  rw [hprod, Finsupp.add_apply, neg_add, zpow_add₀ (hR P).ne']
  ring

end Weight

/-! ### Meromorphic functions with prescribed divisor -/

variable (C σ hSmooth) in
/-- **A meromorphic function `f` on `X_σ` with `div f = N`**, in MDol's chart coefficients:
`f ∈ L(−N)` (`div f ≥ N`), `f⁻¹ ∈ L(N)` (`div f⁻¹ ≥ −N`) and `f · f⁻¹ = 1` off `supp N`. -/
structure XSigmaUnit (N : ComplexFibreAnalyticDivisor C σ) where
  f : complexFibreAnalyticLSubmodule C σ hSmooth (-N)
  finv : complexFibreAnalyticLSubmodule C σ hSmooth N
  mul_inv : ∀ (i : I) (z : ℂ), z ∈ (φ i).target → N ((φ i).symm z) = 0 →
    f.val i z * finv.val i z = 1

namespace XSigmaUnit

variable {N : ComplexFibreAnalyticDivisor C σ} (u : XSigmaUnit C σ hSmooth N)

theorem sub_apply_eq {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N)
    (q : ComplexRationalPoint C σ) : D q - D' q = N q := by
  rw [← h, Finsupp.sub_apply]

theorem hL1 {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N) :
    ∀ q, D q + (-N) q ≤ D' q := fun q => by
  have := sub_apply_eq h q; rw [Finsupp.neg_apply]; omega

theorem hL2 {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N) :
    ∀ q, D' q + N q ≤ D q := fun q => by
  have := sub_apply_eq h q; omega

theorem hΩ1 {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N) :
    ∀ q, D' q ≤ D q - N q := fun q => by
  have := sub_apply_eq h q; omega

theorem hΩ2 {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N) :
    ∀ q, D q ≤ D' q - (-N) q := fun q => by
  have := sub_apply_eq h q; rw [Finsupp.neg_apply]; omega

theorem inv_mul (i : I) (z : ℂ) (hz : z ∈ (φ i).target) (h0 : (-N) ((φ i).symm z) = 0) :
    u.finv.val i z * u.f.val i z = 1 := by
  rw [mul_comm]
  exact u.mul_inv i z hz (by simpa using h0)

/-- **Multiplication by `f`**: `L(D) ≅ L(D')` for `D − D' = N` (inverse: multiplication by
`f⁻¹`). -/
def mL (D D' : ComplexFibreAnalyticDivisor C σ) (h : D - D' = N) :
    complexFibreAnalyticLSubmodule C σ hSmooth D ≃ₗ[ℂ]
      complexFibreAnalyticLSubmodule C σ hSmooth D' :=
  LinearEquiv.ofLinear (xSigmaMulL (-N) D D' (hL1 h) u.f) (xSigmaMulL N D' D (hL2 h) u.finv)
    (LinearMap.ext fun g => xSigmaMulL_comp (hL2 h) (hL1 h) u.finv u.f u.mul_inv g)
    (LinearMap.ext fun g => xSigmaMulL_comp (hL1 h) (hL2 h) u.f u.finv u.inv_mul g)

/-- **Multiplication by `f⁻¹`**: `Ω(D) ≅ Ω(D')` for `D − D' = N`. -/
def mΩ (D D' : ComplexFibreAnalyticDivisor C σ) (h : D - D' = N) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth D ≃ₗ[ℂ]
      complexFibreAnalyticOmegaSubmodule C σ hSmooth D' :=
  LinearEquiv.ofLinear (xSigmaMulΩ N D D' (hΩ1 h) u.finv) (xSigmaMulΩ (-N) D' D (hΩ2 h) u.f)
    (LinearMap.ext fun ω => xSigmaMulΩ_comp (hΩ2 h) (hΩ1 h) u.f u.finv u.inv_mul ω)
    (LinearMap.ext fun ω => xSigmaMulΩ_comp (hΩ1 h) (hΩ2 h) u.finv u.f u.mul_inv ω)

theorem mL_val {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N)
    (g : complexFibreAnalyticLSubmodule C σ hSmooth D) {i : I} {z : ℂ} (hz : z ∈ (φ i).target)
    (hS : (φ i).symm z ∉ mulSupp (-N) D D') :
    (u.mL D D' h g).val i z = u.f.val i z * g.val i z :=
  xSigmaMulL_val (hL1 h) u.f g hz hS

theorem mΩ_val {D D' : ComplexFibreAnalyticDivisor C σ} (h : D - D' = N)
    (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) {i : I} {z : ℂ}
    (hz : z ∈ (φ i).target) (hS : (φ i).symm z ∉ mulSupp N D D') :
    (u.mΩ D D' h ω).val i z = u.finv.val i z * ω.val i z :=
  xSigmaMulΩ_val (hΩ1 h) u.finv ω hz hS

/-- The leading coefficient of `f` at `P`: the coefficient of `z^{N(P)}` in MDol's chart at `P`. -/
def a (P : ComplexRationalPoint C σ) : ℂ :=
  germCoeff (N P) (complexFibreRRCentreAt (hSmooth := hSmooth) P)
    (u.f.val (complexFibreRRChartAt (hSmooth := hSmooth) P))

/-- The leading coefficient of `f⁻¹` at `P`. -/
def b (P : ComplexRationalPoint C σ) : ℂ :=
  germCoeff (-N P) (complexFibreRRCentreAt (hSmooth := hSmooth) P)
    (u.finv.val (complexFibreRRChartAt (hSmooth := hSmooth) P))

theorem ord_f (P : ComplexRationalPoint C σ) :
    ((N P : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (u.f.val (complexFibreRRChartAt (hSmooth := hSmooth) P))
        (complexFibreRRCentreAt (hSmooth := hSmooth) P) := by
  have := complexFibreRRL_order_ge u.f (xSigma_centre_mem (hSmooth := hSmooth) P)
  rw [xSigma_centre_symm] at this
  simpa using this

theorem ord_finv (P : ComplexRationalPoint C σ) :
    ((-N P : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (u.finv.val (complexFibreRRChartAt (hSmooth := hSmooth) P))
        (complexFibreRRCentreAt (hSmooth := hSmooth) P) := by
  have := complexFibreRRL_order_ge u.finv (xSigma_centre_mem (hSmooth := hSmooth) P)
  rwa [xSigma_centre_symm] at this

/-- `a(P) · b(P) = 1`: the leading coefficients of `f` and `f⁻¹` are inverse. -/
theorem a_mul_b (P : ComplexRationalPoint C σ) : u.a P * u.b P = 1 := by
  have hz := xSigma_centre_mem (hSmooth := hSmooth) P
  unfold a b
  rw [← germCoeff_mul (complexFibreRRL_meromorphicAt u.f hz)
    (complexFibreRRL_meromorphicAt u.finv hz) (u.ord_f P) (u.ord_finv P), add_neg_cancel]
  apply germCoeff_eq_of_eventually_const
  filter_upwards [complexFibreRR_eventually_ne_not_mem (S := N.support) hz] with w hw
  rw [neg_zero, zpow_zero, one_mul]
  exact u.mul_inv _ w hw.1 (Finsupp.notMem_support_iff.1 hw.2)

theorem incL_comm' (D D' : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ)
    (h : D - D' = N) (x : complexFibreAnalyticLSubmodule C σ hSmooth (subPt D P)) :
    xSigmaIncL D' P (u.mL _ _ (sub_subPt P h) x) = u.mL D D' h (xSigmaIncL D P x) := by
  classical
  apply complexFibreRRL_ext (D.support ∪ D'.support ∪ (subPt D P).support ∪
    (subPt D' P).support ∪ N.support)
  intro i z hz hS
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hS
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hS
  have hN' : (-N) ((φ i).symm z) = 0 := by simp [h5]
  rw [xSigmaIncL, complexFibreRRLMono_apply_eq _ _ _ _ hz (by simp [h2, h4]),
    u.mL_val _ _ hz (not_mem_mulSupp_iff.2 ⟨hN', h3, h4⟩),
    u.mL_val _ _ hz (not_mem_mulSupp_iff.2 ⟨hN', h1, h2⟩), xSigmaIncL,
    complexFibreRRLMono_apply_eq _ _ _ _ hz (by simp [h1, h3])]

theorem incΩ_comm' (D D' : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ)
    (h : D - D' = N) (x : complexFibreAnalyticOmegaSubmodule C σ hSmooth D) :
    xSigmaIncΩ D' P (u.mΩ D D' h x) = u.mΩ _ _ (sub_subPt P h) (xSigmaIncΩ D P x) := by
  classical
  apply complexFibreRROmega_ext (D.support ∪ D'.support ∪ (subPt D P).support ∪
    (subPt D' P).support ∪ N.support)
  intro i z hz hS
  simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hS
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hS
  rw [xSigmaIncΩ, xSigmaOmegaMono_apply_eq _ _ _ _ hz (by simp [h2, h4]),
    u.mΩ_val _ _ hz (not_mem_mulSupp_iff.2 ⟨h5, h1, h2⟩),
    u.mΩ_val _ _ hz (not_mem_mulSupp_iff.2 ⟨h5, h3, h4⟩), xSigmaIncΩ,
    xSigmaOmegaMono_apply_eq _ _ _ _ hz (by simp [h1, h3])]

theorem lead_comm' (D D' : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ)
    (h : D - D' = N) (x : complexFibreAnalyticLSubmodule C σ hSmooth D) :
    xSigmaLead D' P (u.mL D D' h x) = u.a P * xSigmaLead D P x := by
  have hz := xSigma_centre_mem (hSmooth := hSmooth) P
  have hev : (u.mL D D' h x).val (complexFibreRRChartAt (hSmooth := hSmooth) P) =ᶠ[𝓝[≠]
      complexFibreRRCentreAt (hSmooth := hSmooth) P]
      fun w => u.f.val (complexFibreRRChartAt (hSmooth := hSmooth) P) w *
        x.val (complexFibreRRChartAt (hSmooth := hSmooth) P) w :=
    xSigmaMulLFun_eventually (hL1 h) u.f x hz
  have hx := complexFibreRRL_order_ge x hz
  rw [xSigma_centre_symm] at hx
  have hm : -D' P = N P + -D P := by have := sub_apply_eq h P; omega
  rw [xSigmaLead_eq_germ, xSigmaLead_eq_germ, germCoeff_congr hev, hm,
    germCoeff_mul (complexFibreRRL_meromorphicAt u.f hz) (complexFibreRRL_meromorphicAt x hz)
      (u.ord_f P) hx]
  rfl

theorem res_comm' (D D' : ComplexFibreAnalyticDivisor C σ) (P : ComplexRationalPoint C σ)
    (h : D - D' = N) (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth (subPt D P)) :
    u.a P * xSigmaRes D' P (u.mΩ _ _ (sub_subPt P h) ω) = xSigmaRes D P ω := by
  have hz := xSigma_centre_mem (hSmooth := hSmooth) P
  have hev : (u.mΩ _ _ (sub_subPt P h) ω).val (complexFibreRRChartAt (hSmooth := hSmooth) P)
      =ᶠ[𝓝[≠] complexFibreRRCentreAt (hSmooth := hSmooth) P]
      fun w => u.finv.val (complexFibreRRChartAt (hSmooth := hSmooth) P) w *
        ω.val (complexFibreRRChartAt (hSmooth := hSmooth) P) w :=
    xSigmaMulΩFun_eventually (hΩ1 (sub_subPt P h)) u.finv ω hz
  have hω := complexFibreRROmega_order_ge ω hz
  rw [xSigma_centre_symm] at hω
  have hm : (subPt D' P) P = -N P + (subPt D P) P := by
    rw [subPt_apply_self, subPt_apply_self]; have := sub_apply_eq h P; omega
  rw [xSigmaRes_eq, xSigmaRes_eq, germCoeff_congr hev, hm,
    germCoeff_mul (complexFibreRRL_meromorphicAt u.finv hz)
      (complexFibreRROmega_meromorphicAt ω hz) (u.ord_finv P) hω, ← mul_assoc]
  change u.a P * u.b P * _ = _
  rw [u.a_mul_b, one_mul]

variable (G : ComplexRationalPoint C σ → ComplexRationalPoint C σ → ℝ)
  (hG : ∀ p q, q ≠ p → 0 < G p q) (hR : ∀ p, 0 < xSigmaResNorm (hSmooth := hSmooth) G p)

/-- **`f` is a Green isometry**: on every fibre, `f : O(N) → O` is an isometry for the canonical
admissible metric `‖1‖_{O(N)}(x) = Π_y G(y, x)^{N(y)}`, i.e. the leading coefficient of `f` at
every `P` has norm `κ_G(N, P) = ‖dz‖_G(P)^{−N(P)} · Π_{y ≠ P} G(y, P)^{N(y)}`. This is the
leading-term form of `|f| = Π_y G(y, ·)^{N(y)}` (Green's expansion of `log |f|`, the constant
normalized to `0`). -/
def IsGreenIsometry : Prop :=
  ∀ P : ComplexRationalPoint C σ, ‖u.a P‖ = xSigmaFibreWeight (hSmooth := hSmooth) G N P

/-- **`|f| = Π_y G(y, ·)^{N(y)}`** off `supp N` (the global form of a Green isometry; Green's
expansion `log |f| = Σ_y N(y) log G(y, ·)` with the constant normalized to `0`). -/
def IsGreenNorm : Prop :=
  ∀ (i : I) (z : ℂ), z ∈ (φ i).target → N ((φ i).symm z) = 0 →
    ‖u.f.val i z‖ = ∏ y ∈ N.support, G y ((φ i).symm z) ^ (N y)

include hG hR in
theorem κ_comm' (hiso : u.IsGreenIsometry G) (D D' : ComplexFibreAnalyticDivisor C σ)
    (P : ComplexRationalPoint C σ) (h : D - D' = N) :
    ‖u.a P‖ * xSigmaFibreWeight (hSmooth := hSmooth) G D' P =
      xSigmaFibreWeight (hSmooth := hSmooth) G D P := by
  have hD : D = N + D' := by rw [← h, sub_add_cancel]
  rw [hiso P, hD, xSigmaFibreWeight_add G hG hR]

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- **The isometric shift of an actual meromorphic function** (T1-ii (a)): multiplication by `f`
on `L` and by `f⁻¹` on `Ω` is a `ShiftIso` of the insertion data of `X_σ` for `G`, provided `f`
is a Green isometry. -/
def shiftIso (hiso : u.IsGreenIsometry G) :
    ShiftIso (xSigmaInsertionData C σ hSmooth G hG hR) N where
  mL := u.mL
  mΩ := u.mΩ
  a := u.a
  incL_comm := u.incL_comm'
  incΩ_comm := u.incΩ_comm'
  lead_comm := u.lead_comm'
  res_comm := u.res_comm'
  κ_comm := u.κ_comm' G hG hR hiso

end XSigmaUnit

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Theta.LambdaLine

theorem volFactor_of_finrank_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (e : V ≃ₗ[ℂ] W) (h : finrank ℂ V = 0) : volFactor e = 1 := by
  have hW : finrank ℂ W = 0 := by rw [← e.finrank_eq, h]
  have := volAbs_equiv_comp e (fun i : Fin 0 => i.elim0)
  rw [volAbs_zero hW, volAbs_zero h, mul_one] at this
  exact this.symm

namespace ShiftIso

variable {X AL AΩ : Type*} [AddCommGroup AL] [Module ℂ AL] [AddCommGroup AΩ] [Module ℂ AΩ]
  {d : InsertionData X AL AΩ} {N : X →₀ ℤ} (e : ShiftIso d N)

/-- At a divisor with `L(D) = Ω(D) = 0` the defect of `e` is `ν(D')/ν(D)`. -/
theorem ratio_of_finrank_zero (ν : (X →₀ ℤ) → ℝ) (D D' : X →₀ ℤ) (h : D - D' = N)
    (hL : finrank ℂ (d.L D) = 0) (hΩ : finrank ℂ (d.Ω D) = 0) :
    e.ratio ν D D' h = ν D' / ν D := by
  unfold ratio
  rw [volFactor_of_finrank_zero _ hL, volFactor_of_finrank_zero _ hΩ, mul_one, mul_one]

include e in
/-- **The defect `c_e = ν(E − N)/ν(E)` is one constant** for all `E` with `L(E) = Ω(E) = 0`. -/
theorem nu_ratio_const {ν : (X →₀ ℤ) → ℝ} (hν : d.IsSystem ν) (E E' : X →₀ ℤ)
    (hL : finrank ℂ (d.L E) = 0) (hΩ : finrank ℂ (d.Ω E) = 0)
    (hL' : finrank ℂ (d.L E') = 0) (hΩ' : finrank ℂ (d.Ω E') = 0) :
    ν (E - N) / ν E = ν (E' - N) / ν E' := by
  rw [← e.ratio_of_finrank_zero ν E (E - N) (sub_sub_cancel E N) hL hΩ,
    ← e.ratio_of_finrank_zero ν E' (E' - N) (sub_sub_cancel E' N) hL' hΩ',
    e.ratio_eq hν]

/-- An isometry at `(D, D')` with `L(D) = Ω(D) = 0` means `ν(D') = ν(D)`. -/
theorem nu_eq_of_isIsometryAt {ν : (X →₀ ℤ) → ℝ} {D D' : X →₀ ℤ} {h : D - D' = N}
    (H : e.IsIsometryAt ν D D' h) (hL : finrank ℂ (d.L D) = 0) (hΩ : finrank ℂ (d.Ω D) = 0) :
    ν D' = ν D := by
  have hL' : finrank ℂ (d.L D') = 0 := by rw [← (e.mL D D' h).finrank_eq, hL]
  have hΩ' : finrank ℂ (d.Ω D') = 0 := by rw [← (e.mΩ D D' h).finrank_eq, hΩ]
  have := H 0 0 (fun i => i.elim0) (fun i => i.elim0)
  rwa [volAbs_zero hL, volAbs_zero hΩ, volAbs_zero hL', volAbs_zero hΩ', mul_one, mul_one,
    mul_one, mul_one] at this

end ShiftIso

end ArithCoh.Theta.LambdaLine

namespace ArithCoh.Faltings.Noether

local instance faltingsLambdaT1iiTopology' {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance faltingsLambdaT1iiCompact {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    CompactSpace (ComplexRationalPoint C σ) :=
  complexRationalPoint_compactSpace C σ
local instance faltingsLambdaT1iiT2 {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    T2Space (ComplexRationalPoint C σ) :=
  complexRationalPoint_t2Space C σ

section GreenGlobal

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "GA" => complexFibreMultiplicativeGreen C σ hSmooth P A hConnected
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

/-- **The global Green norm `|f| = Π G_A(y, ·)^{N(y)}` gives the fibre isometry**: the leading
coefficient of `f` at `Q` has norm `‖dz‖(Q)^{−N(Q)} · Π_{y ≠ Q} G_A(y, Q)^{N(y)}` (limit
`w → z(Q)` of `|w − z(Q)|^{−N(Q)} |f(w)|`, with `|w − z(Q)| / G_A(Q, ·) → ‖dz‖(Q)` and continuity
of `G_A(y, ·)` at `Q ≠ y`). -/
theorem xSigmaUnit_isGreenIsometry_of_greenNorm {N : ComplexFibreAnalyticDivisor C σ}
    (u : XSigmaUnit C σ hSmooth N) (hn : u.IsGreenNorm (GA)) : u.IsGreenIsometry (GA) := by
  classical
  intro Q
  have hQ : Q ∈ (φ (complexFibreRRChartAt (hSmooth := hSmooth) Q)).source :=
    complexFibreRRChartAt_mem (hSmooth := hSmooth) Q
  have hz := xSigma_centre_mem (hSmooth := hSmooth) Q
  have hzQ := xSigma_centre_symm (hSmooth := hSmooth) Q
  set c := complexFibreRRChartAt (hSmooth := hSmooth) Q with hc
  set z₀ := complexFibreRRCentreAt (hSmooth := hSmooth) Q with hz₀
  set T := insert Q N.support with hT
  have h1 : Tendsto (fun w => ‖(w - z₀) ^ (-N Q) * u.f.val c w‖) (𝓝[≠] z₀) (𝓝 ‖u.a Q‖) :=
    (germCoeff_tendsto (complexFibreRRL_meromorphicAt u.f hz) (u.ord_f Q)).norm
  obtain ⟨r, hr, hrt⟩ := green_ratio_tendsto C σ hSmooth P A hConnected Q c hQ
  have hrt' : Tendsto (fun w => ‖w - z₀‖ / GA Q ((φ c).symm w)) (𝓝[≠] z₀) (𝓝 r) := hrt
  have hR : xSigmaResNorm (hSmooth := hSmooth) (GA) Q = r :=
    xSigmaResNorm_eq_of_tendsto C σ hSmooth P A hConnected Q hrt
  have hsymm : Tendsto (φ c).symm (𝓝[≠] z₀) (𝓝 Q) := by
    rw [← hzQ]
    exact ((φ c).continuousAt_symm hz).tendsto.mono_left nhdsWithin_le_nhds
  have hGy : ∀ y, Tendsto (fun w => GA y ((φ c).symm w)) (𝓝[≠] z₀) (𝓝 (GA y Q)) := fun y =>
    ((complexFibreMultiplicativeGreen_continuous C σ hSmooth P A hConnected y).tendsto Q).comp
      hsymm
  have h2 : Tendsto (fun w => (‖w - z₀‖ / GA Q ((φ c).symm w)) ^ (-N Q) *
      ∏ y ∈ T.erase Q, GA y ((φ c).symm w) ^ (N y)) (𝓝[≠] z₀)
      (𝓝 (r ^ (-N Q) * ∏ y ∈ T.erase Q, GA y Q ^ (N y))) :=
    (hrt'.zpow₀ _ (Or.inl hr.ne')).mul (tendsto_finset_prod _ fun y hy =>
      (hGy y).zpow₀ _ (Or.inl (xSigmaGreen_pos' C σ hSmooth P A hConnected y Q
        (Finset.mem_erase.1 hy).1.symm).ne'))
  have heq : (fun w => ‖(w - z₀) ^ (-N Q) * u.f.val c w‖) =ᶠ[𝓝[≠] z₀]
      fun w => (‖w - z₀‖ / GA Q ((φ c).symm w)) ^ (-N Q) *
        ∏ y ∈ T.erase Q, GA y ((φ c).symm w) ^ (N y) := by
    filter_upwards [complexFibreRR_eventually_ne_not_mem (S := T) hz] with w hw
    have hxQ : (φ c).symm w ≠ Q := fun h => hw.2 (h ▸ Finset.mem_insert_self _ _)
    have hxN : N ((φ c).symm w) = 0 := Finsupp.notMem_support_iff.1
      (fun h => hw.2 (Finset.mem_insert_of_mem h))
    have hGQ := (xSigmaGreen_pos' C σ hSmooth P A hConnected Q _ hxQ).ne'
    have hprod : ∏ y ∈ N.support, GA y ((φ c).symm w) ^ (N y) =
        GA Q ((φ c).symm w) ^ (N Q) * ∏ y ∈ T.erase Q, GA y ((φ c).symm w) ^ (N y) := by
      rw [Finset.mul_prod_erase T (fun y => GA y ((φ c).symm w) ^ (N y)) (Finset.mem_insert_self _ _)]
      refine Finset.prod_subset (Finset.subset_insert _ _) fun y _ hy => ?_
      rw [Finsupp.notMem_support_iff.1 hy, zpow_zero]
    rw [norm_mul, norm_zpow, hn c w hw.1 hxN, hprod, div_zpow, zpow_neg (GA Q _), div_inv_eq_mul]
    ring
  have hlim := tendsto_nhds_unique h1 (h2.congr' heq.symm)
  rw [hlim, xSigmaFibreWeight_eq_of_subset (GA) (Finset.subset_insert Q N.support) Q, hR]

end GreenGlobal

section MuAr

open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.RelativeCanonical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (hg : 0 < complexFibreAnalyticGenus C.toProjectiveFlatRelativeCurve σ hSmooth)
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  [ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]
  [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)]

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S₀" => complexFibrePartitionHolAtlas C.toProjectiveFlatRelativeCurve σ hSmooth P
local notation "GAr" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "hGAr" => xSigmaGreen_pos' C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "hRAr" => xSigmaGreen_resNorm_pos C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "dAr" => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve σ hSmooth P
  (arakelovMuAr C σ hSmooth hGI hg) hConnected
local notation "hRC" p₀ => xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀
local notation "θN" p₀ => xSigmaThetaNormPic C.toProjectiveFlatRelativeCurve σ hSmooth P hConnected
  (xSigmaMarkingD_riemannClassical C σ hSmooth P hg hConnected p₀)

/-- **Abel's theorem** (the direction "principal ⇒ zero in the Jacobian"), for differences of two
divisors `ΣP − Q`, `ΣP' − Q'` of degree `g − 1`: if `(ΣP − Q) − (ΣP' − Q')` is the divisor of a
meromorphic function on `X_σ`, both have the same point in `Pic_{g−1} ≅ Jac` (`picToJac`).
A named hypothesis: Abel's theorem is not available in the tree. -/
def XSigmaAbelPrincipal (p₀ : ComplexRationalPoint C₀ σ) : Prop :=
  ∀ (N : ComplexFibreAnalyticDivisor C₀ σ), XSigmaUnit C₀ σ hSmooth N →
    ∀ (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ),
      (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) -
          (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) = N →
        haveI := hConnected; NondegChainMarking.picToJac (hRC p₀) Pt Q =
          NondegChainMarking.picToJac (hRC p₀) Pt' Q'

omit [Nonempty (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)] in
/-- **T1-ii, the defect of an actual `f` is a constant** (unconditional): for every meromorphic
`f` on `X_σ` that is a Green isometry for `G_{μ_Ar}`, with `div f = N`, and every Theorem-1
system `ν`, the ratio `ν(E − div f)/ν(E)` is the same for all `E` with `L(E) = Ω(E) = 0`
(more generally the defect of `λ(D) ≅ λ(D − div f)` is the same for all `D`). -/
theorem xSigma_T1ii_ratio_const {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    {N : ComplexFibreAnalyticDivisor C₀ σ} (u : XSigmaUnit C₀ σ hSmooth N)
    (hiso : u.IsGreenIsometry GAr) (E E' : ComplexFibreAnalyticDivisor C₀ σ)
    (hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0)
    (hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0)
    (hL' : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E') = 0)
    (hΩ' : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E') = 0) :
    ν (E - N) / ν E = ν (E' - N) / ν E' :=
  (u.shiftIso GAr hGAr hRAr hiso).nu_ratio_const hν E E' hL hΩ hL' hΩ'

/-- **T1-ii on `X_σ`** (Faltings p.396, Theorem 1 (ii), for `O(D) ≅ O(D − div f)`): let `f` be a
meromorphic function on `X_σ` with `div f = N`, a Green isometry for `G_{μ_Ar}`
(`|f| = Π G(y, ·)^{N(y)}`, leading-term form), with `N = (ΣP − Q) − (ΣP' − Q')` for two divisors of
degree `g − 1` in general position. Under Abel's theorem (`XSigmaAbelPrincipal`), multiplication by
`f` (on `L`) and `f⁻¹` (on `Ω`) induces isometries `λ(RΓ(O(D))) ≅ λ(RΓ(O(D − div f)))` for
**every** divisor `D` and every Theorem-1 system `ν`. -/
theorem xSigma_T1ii (p₀ : ComplexRationalPoint C₀ σ)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    {N : ComplexFibreAnalyticDivisor C₀ σ} (u : XSigmaUnit C₀ σ hSmooth N)
    (hiso : u.IsGreenIsometry GAr)
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hN : (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) -
      (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) = N)
    (D D' : ComplexFibreAnalyticDivisor C₀ σ) (h : D - D' = N) :
    (u.shiftIso GAr hGAr hRAr hiso).IsIsometryAt ν D D' h :=
  xSigma_T1i C σ hSmooth P hGI hg hConnected p₀ hν (u.shiftIso GAr hGAr hRAr hiso) Pt Pt' Q Q'
    hgen hgen' hN (hAbel N u Pt Pt' Q Q' hN) D D' h

/-- **T1-ii, the norms**: in the situation of `xSigma_T1ii`, `ν(E − div f) = ν(E)` for every `E`
with `L(E) = Ω(E) = 0` (e.g. every `E` of degree `g − 1` with `h⁰(E) = 0`). -/
theorem xSigma_T1ii_nu (p₀ : ComplexRationalPoint C₀ σ)
    (hAbel : XSigmaAbelPrincipal C σ hSmooth P hg hConnected p₀)
    {ν : ComplexFibreAnalyticDivisor C₀ σ → ℝ} (hν : (dAr).IsSystem ν)
    {N : ComplexFibreAnalyticDivisor C₀ σ} (u : XSigmaUnit C₀ σ hSmooth N)
    (hiso : u.IsGreenIsometry GAr)
    (Pt Pt' : Fin (genus (S₀)) → ComplexRationalPoint C₀ σ) (Q Q' : ComplexRationalPoint C₀ σ)
    (hgen : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt Q)
    (hgen' : FaltingsDeltaGeneral C₀ σ (genus (S₀)) (θN p₀)
      (detNormXSigma C σ hSmooth P hGI hg hConnected) Pt' Q')
    (hN : (∑ j, Finsupp.single (Pt j) 1 - Finsupp.single Q 1) -
      (∑ j, Finsupp.single (Pt' j) 1 - Finsupp.single Q' 1) = N)
    (E : ComplexFibreAnalyticDivisor C₀ σ)
    (hL : finrank ℂ (complexFibreAnalyticLSubmodule C₀ σ hSmooth E) = 0)
    (hΩ : finrank ℂ (complexFibreAnalyticOmegaSubmodule C₀ σ hSmooth E) = 0) :
    ν (E - N) = ν E :=
  (u.shiftIso GAr hGAr hRAr hiso).nu_eq_of_isIsometryAt
    (xSigma_T1ii C σ hSmooth P hGI hg hConnected p₀ hAbel hν u hiso Pt Pt' Q Q' hgen hgen' hN E
      (E - N) (sub_sub_cancel E N)) hL hΩ

end MuAr

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Theta.LambdaLine.XSigmaUnit.shiftIso
#print axioms ArithCoh.Theta.LambdaLine.xSigmaFibreWeight_add
#print axioms ArithCoh.Faltings.Noether.xSigmaUnit_isGreenIsometry_of_greenNorm
#print axioms ArithCoh.Faltings.Noether.xSigma_T1ii_ratio_const
#print axioms ArithCoh.Faltings.Noether.xSigma_T1ii
#print axioms ArithCoh.Faltings.Noether.xSigma_T1ii_nu
