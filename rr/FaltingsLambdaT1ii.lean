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
`κ(A + B, P) = κ(A, P) κ(B, P)` is `xSigmaFibreWeight_add`.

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

end ArithCoh.Theta.LambdaLine
