import FaltingsRRFibreDivisorHodge
import FaltingsArakelovAdmissibleGreen

/-! # A02 (M5b): the Arakelov principal divisor `div̂ f` and `(div̂ f, D) = 0`

Faltings §2, pp. 389–392. For a nonzero rational function `f ∈ K(X)ˣ`:

* `arakelovLogAbs C σ f x = log |f(x)|` at a complex point `x` of `X_σ`: the germ of `f` at the
  image point of `x` is evaluated through `Scheme.stalkClosedPointTo` (if `f` is regular there;
  if only `f⁻¹` is, `−log |f⁻¹(x)|`; at an indeterminate point `0`, never used since points have
  area `0`).
* `arakelovPrincipalFibreCoeff C hSmooth P A f w = c_w(f) = −V_w⁻¹ ∫ log |f|_w dμ_A`
  (`V_w = μ_A(X_w)`; for the normalised Arakelov measure `V_w = 1` and this is Faltings'
  `−∫ log |f|_w dμ`). The `V_w⁻¹` matches the mean-zero normalisation of the HEAD Green
  potential (`complexFibreNormalizedLogPotential_integral`).
* `arakelovPrincipal C hregular hSmooth P A f = div̂ f = (div f, c(f))`, finite part the M12
  divisor `actualRRFiniteOrdDivisor` and an explicit real coefficient `c_w(f)` at every `F_w`:
  `arakelovPrincipal_eq_sum` writes it as `div f + Σ_w c_w(f)·F_w`.

Proved (for every `ArakelovPairingSpec S`, in particular `actualRRIntersection`):

* generators, unconditionally:
  - `arakelovPrincipal_genericDegree`: `deg_K (div f) = 0` (from `O(div f) ≅ O_X` and the native
    Euler readback `RR.divisorSheaf_nativeEuler`);
  - `arakelovPrincipal_pair_infiniteFibre`: `(div̂ f, t·F_w) = 0`;
  - `arakelovPrincipal_pair_vertical`: `(div̂ f, V) = 0` for a vertical prime `V`
    (degree of a principal divisor on a fibre component is `0`);
  - `arakelovPrincipal_pair_finitePrime`: `(div̂ f, p)` is the explicit row
    `Σ_q ord_q(f) κ(p,q) + deg p · Σ_w ε_w c_w(f)`; `arakelovPrincipalRow_horizontal_split`
    splits it, off the support of `div f`, into finite Cartier lengths and Green terms;
* linear extension: `arakelovPrincipal_pair_eq_zero_of_generators`;
* `arakelovPrincipal_pair_eq_zero`: `(div̂ f, D) = 0` for every `D`, GIVEN the named Prop
  `ArakelovPrincipalHorizontalBalance` (the horizontal-generator equation);
  `arakelovPrincipal_pair_eq_zero_iff` shows that this Prop is also necessary, so it is exactly
  what remains.

## Obstruction

`ArakelovPrincipalHorizontalBalance f`: for every horizontal prime `p`,
`Σ_q ord_q(f) κ(p,q) + deg p · Σ_w ε_w c_w(f) = 0`. Mathematically it is Green's expansion
`log |f|_w = Σ_q ord_q(f) Σ_{x ∈ q_w} log G_w(x,·) − c_w(f)` (the archimedean integration by
parts) together with the finite computation `Σ_q ord_q(f)·(q,p)_fin = −Σ_v log |f|_p|_v` and
the product formula on `K(p)`. Neither the evaluation of the Cartier lengths of `div f` along a
horizontal prime nor the identification of `div f` restricted to `X_w` with the zeros/poles of
`f` on `X_w(ℂ)` exists in the tree, so the Prop is not split further.

No private declaration of another module is named in this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge
open scoped Classical BigOperators

namespace ArithCoh.Faltings.RR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]

/-! ### `log |f|` on the complex points -/

section Eval
variable (σ : K →+* ℂ)

/-- The point of `C.X` under a complex point of `X_σ`. -/
def arakelovComplexPointCenter (x : ComplexRationalPoint C σ) : C.X :=
  (ComplexRationalPoint.toArithmetic C σ x).base (IsLocalRing.closedPoint (CommRingCat.of ℂ))

/-- Evaluation of germs at a complex point: `O_{X, x} → ℂ`. -/
def arakelovComplexPointValue (x : ComplexRationalPoint C σ) :
    C.X.presheaf.stalk (arakelovComplexPointCenter C σ x) →+* ℂ :=
  (Scheme.stalkClosedPointTo (ComplexRationalPoint.toArithmetic C σ x)).hom

/-- `log |f(x)|` for a rational function `f` at a complex point `x` of `X_σ`. -/
def arakelovLogAbs (f : C.X.functionField) (x : ComplexRationalPoint C σ) : ℝ :=
  if h : ∃ s, algebraMap (C.X.presheaf.stalk (arakelovComplexPointCenter C σ x))
      C.X.functionField s = f then
    Real.log ‖arakelovComplexPointValue C σ x h.choose‖
  else if h' : ∃ s, algebraMap (C.X.presheaf.stalk (arakelovComplexPointCenter C σ x))
      C.X.functionField s = f⁻¹ then
    -Real.log ‖arakelovComplexPointValue C σ x h'.choose‖
  else 0

end Eval

variable (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovPrincipalTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
local instance arakelovPrincipalMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) :=
  borel (ComplexRationalPoint C w.embedding)

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-! ### The divisor `div̂ f` -/

/-- **`c_w(f) = −V_w⁻¹ ∫ log |f|_w dμ_A`**, the coefficient of `F_w` in `div̂ f`. -/
def arakelovPrincipalFibreCoeff (f : C.X.functionFieldˣ) (w : InfinitePlace K) : ℝ :=
  -((Measure.real (complexFibreGlobalAreaMeasure C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)) Set.univ)⁻¹ *
    ∫ x, arakelovLogAbs C w.embedding (f : C.X.functionField) x
      ∂(complexFibreGlobalAreaMeasure C w.embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P w) (A w)))

/-- **The Arakelov principal divisor** `div̂ f = Σ_p ord_p(f)·p + Σ_w c_w(f)·F_w`. -/
def arakelovPrincipal (f : C.X.functionFieldˣ) : RR.Divisor C :=
  (actualRRFiniteOrdDivisor C hregular f, arakelovPrincipalFibreCoeff C hSmooth P A f)

theorem arakelovPrincipal_fst (f : C.X.functionFieldˣ) :
    (arakelovPrincipal C hregular hSmooth P A f).1 = actualRRFiniteOrdDivisor C hregular f := rfl

theorem arakelovPrincipal_snd (f : C.X.functionFieldˣ) (w : InfinitePlace K) :
    (arakelovPrincipal C hregular hSmooth P A f).2 w = arakelovPrincipalFibreCoeff C hSmooth P A f w :=
  rfl

/-- The `F_w` parts are explicit: `div̂ f = div f + Σ_w c_w(f)·F_w`. -/
theorem arakelovPrincipal_eq_sum (f : C.X.functionFieldˣ) :
    arakelovPrincipal C hregular hSmooth P A f =
      includeFinite (RR.Prime C) (InfinitePlace K) (actualRRFiniteOrdDivisor C hregular f) +
        ∑ w : InfinitePlace K, infiniteFibre (RR.Prime C) (InfinitePlace K) w
          (arakelovPrincipalFibreCoeff C hSmooth P A f w) := by
  apply Prod.ext
  · simp only [arakelovPrincipal, includeFinite, infiniteFibre, includeInfinite, Prod.fst_add, Prod.fst_sum,
      Finset.sum_const_zero, add_zero]
  · funext z
    simp only [arakelovPrincipal, includeFinite, infiniteFibre, includeInfinite, Prod.snd_add, Prod.snd_sum,
      Pi.add_apply, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add,
      Pi.zero_apply]

/-! ### Generic degree of a principal divisor -/

omit [IsIntegral C.X] in
/-- Generic `H⁰ − H¹` ranks are invariant under isomorphism. -/
theorem arakelovPrincipal_originalHRRank_iso {L M : C.X.Modules} (e : L ≅ M) (q : ℕ) :
    originalHRRank C L q = originalHRRank C M q :=
  (LinearEquiv.baseChange (𝓞 K) K _ _
    (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f) e q)).finrank_eq

/-- **`deg_K (div f) = 0`**. -/
theorem arakelovPrincipal_genericDegree (f : C.X.functionFieldˣ) :
    finiteGenericDegree (RR.primeGenericDegree C hregular hdim)
      (actualRRFiniteOrdDivisor C hregular f) = 0 := by
  obtain ⟨e⟩ := actualRRDivisorSheaf_principal C hregular hdim f
  have h := RR.divisorSheaf_nativeEuler C hregular hdim (actualRRFiniteOrdDivisor C hregular f, 0)
  rw [arakelovPrincipal_originalHRRank_iso C e 0, arakelovPrincipal_originalHRRank_iso C e 1]
    at h
  unfold finiteGenericDegree Finsupp.sum
  linarith

/-! ### Generators and the linear extension -/

section Pairing
variable {C hregular hdim hSmooth P A hConnected}

local notation "κ" => actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected

/-- **Linear extension.** A divisor orthogonal to every prime and every `t·F_w` is
orthogonal to everything. -/
theorem arakelovPrincipal_pair_eq_zero_of_generators
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected) (X : RR.Divisor C)
    (hp : ∀ p : RR.Prime C, S.pair X (finitePrime (RR.Prime C) (InfinitePlace K) p) = 0)
    (hw : ∀ (w : InfinitePlace K) (t : ℝ),
      S.pair X (infiniteFibre (RR.Prime C) (InfinitePlace K) w t) = 0)
    (D : RR.Divisor C) : S.pair X D = 0 := by
  let g : RR.Divisor C →+ ℝ := AddMonoidHom.mk' (S.pair X) (S.add_right X)
  change g D = 0
  have hD : D = includeFinite (RR.Prime C) (InfinitePlace K) D.1 +
      ∑ w : InfinitePlace K, infiniteFibre (RR.Prime C) (InfinitePlace K) w (D.2 w) := by
    apply Prod.ext
    · simp only [includeFinite, infiniteFibre, includeInfinite, Prod.fst_add, Prod.fst_sum,
        Finset.sum_const_zero, add_zero]
    · funext z
      simp only [includeFinite, infiniteFibre, includeInfinite, Prod.snd_add, Prod.snd_sum,
        Pi.add_apply, Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true, zero_add,
        Pi.zero_apply]
  have hfin : ∀ d : RR.Prime C →₀ ℤ, g (includeFinite (RR.Prime C) (InfinitePlace K) d) = 0 := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => exact g.map_zero
    | add a b ha hb =>
        have hadd : includeFinite (RR.Prime C) (InfinitePlace K) (a + b) =
            includeFinite (RR.Prime C) (InfinitePlace K) a +
              includeFinite (RR.Prime C) (InfinitePlace K) b := by
          apply Prod.ext
          · rfl
          · exact (add_zero (0 : InfinitePlace K → ℝ)).symm
        rw [hadd, g.map_add, ha, hb, add_zero]
    | single p n =>
        have hs : includeFinite (RR.Prime C) (InfinitePlace K) (Finsupp.single p n) =
            n • finitePrime (RR.Prime C) (InfinitePlace K) p := by
          apply Prod.ext
          · change Finsupp.single p n = n • Finsupp.single p (1 : ℤ)
            rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          · change (0 : InfinitePlace K → ℝ) = n • (0 : InfinitePlace K → ℝ)
            rw [smul_zero]
        rw [hs, map_zsmul]
        change n • S.pair X (finitePrime (RR.Prime C) (InfinitePlace K) p) = 0
        rw [hp p, smul_zero]
  rw [hD, g.map_add, hfin, map_sum, zero_add]
  exact Finset.sum_eq_zero fun w _ => hw w (D.2 w)

variable (C hregular hdim hSmooth P A hConnected) in
/-- The row of `div̂ f` at a prime `p`:
`Σ_q ord_q(f) κ(p, q) + deg p · Σ_w ε_w c_w(f)` (this is `(p, div̂ f)`). -/
def arakelovPrincipalRow (f : C.X.functionFieldˣ) (p : RR.Prime C) : ℝ :=
  (actualRRFiniteOrdDivisor C hregular f).sum (fun q a => (a : ℝ) * κ p q) +
    RR.primeGenericDegree C hregular hdim p *
      ∑ w : InfinitePlace K, (w.mult : ℝ) * arakelovPrincipalFibreCoeff C hSmooth P A f w

/-- **Generator `p`.** `(div̂ f, p)` is the explicit row. -/
theorem arakelovPrincipal_pair_finitePrime
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ) (p : RR.Prime C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f)
        (finitePrime (RR.Prime C) (InfinitePlace K) p) =
      arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p := by
  rw [S.symm, S.pair_eq_formula]
  change finiteKernelPair κ (Finsupp.single p 1) (actualRRFiniteOrdDivisor C hregular f) +
      finiteGenericDegree (RR.primeGenericDegree C hregular hdim) (Finsupp.single p 1) *
        archFibreMass (arakelovPrincipalFibreCoeff C hSmooth P A f) +
      finiteGenericDegree (RR.primeGenericDegree C hregular hdim)
        (actualRRFiniteOrdDivisor C hregular f) * archFibreMass 0 = _
  simp only [finiteKernelPair, finiteGenericDegree, archFibreMass_zero, mul_zero, add_zero]
  rw [Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul]),
    Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul])]
  simp only [Int.cast_one, one_mul, arakelovPrincipalRow, archFibreMass]

/-- **Generator `t·F_w`.** `(div̂ f, t·F_w) = t ε_w deg_K(div f) = 0`. -/
theorem arakelovPrincipal_pair_infiniteFibre
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ) (w : InfinitePlace K) (t : ℝ) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f)
      (infiniteFibre (RR.Prime C) (InfinitePlace K) w t) = 0 := by
  rw [S.fibre_right]
  change t * (w.mult : ℝ) * finiteGenericDegree (RR.primeGenericDegree C hregular hdim)
    (actualRRFiniteOrdDivisor C hregular f) = 0
  rw [arakelovPrincipal_genericDegree C hregular hdim f, mul_zero]

/-- The native restriction degree of `O(div f)` to a vertical component is `0`:
`Σ_q ord_q(f) · deg(O(q)|_c) = 0`. -/
theorem arakelovPrincipal_nativeRestrictionDegree (f : C.X.functionFieldˣ)
    (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    (actualRRFiniteOrdDivisor C hregular f).sum
      (fun q a => a * actualRRNativePrimeRestrictionDegree C c hc hregular hdim q) = 0 := by
  obtain ⟨e⟩ := actualRRDivisorSheaf_principal C hregular hdim f
  have h0 := (actualRRNativeRestrictionDegree_iso C c hc _ _
    (RR.divisorSheaf_locallyRankOne C hregular hdim (actualRRFiniteOrdDivisor C hregular f, 0))
      _ e).trans (actualRRNativeRestrictionDegree_unit C c hc)
  rw [actualRRNativeRestrictionDegree_divisorSheaf] at h0
  exact h0

/-- **Generator `V` vertical.** `(div̂ f, V) = 0`: the row is `log N(v) · deg(O(div f)|_V) = 0`. -/
theorem arakelovPrincipalRow_vertical (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) :
    arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0 := by
  let S := ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected
  have hκ : ∀ q, κ p q = (actualRRNativePrimeRestrictionDegree C p hp hregular hdim q : ℝ) *
      Real.log (Ideal.absNorm (C.f p.1).asIdeal : ℝ) := fun q =>
    (S.pair_prime p q).symm.trans (faltingsHodge_pair_vertical_eq_degree S p q hp)
  have h0 := arakelovPrincipal_nativeRestrictionDegree (hregular := hregular) (hdim := hdim) f p hp
  unfold arakelovPrincipalRow
  rw [RR.primeGenericDegree_vertical C hregular hdim p hp, zero_mul, add_zero]
  simp_rw [hκ]
  have hcast := congrArg (fun z : ℤ => (z : ℝ) * Real.log (Ideal.absNorm (C.f p.1).asIdeal : ℝ)) h0
  simp only [Int.cast_zero, zero_mul, Finsupp.sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
    at hcast
  rw [Finsupp.sum, ← hcast]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

theorem arakelovPrincipal_pair_vertical
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ) (p : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f)
      (finitePrime (RR.Prime C) (InfinitePlace K) p) = 0 := by
  rw [arakelovPrincipal_pair_finitePrime, arakelovPrincipalRow_vertical f p hp]

/-- **Horizontal row, explicit.** Off the support of `div f`, the row at a prime is the finite
Cartier part, plus at every `w` the Green part, plus the `c_w(f)` part. -/
theorem arakelovPrincipalRow_split (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support) :
    arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p =
      ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
          ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
            actualRRDistinctPrimeFiniteIntersection C hdim p q.1 (fun h => hpf (h ▸ q.2)) +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support,
            ((actualRRFiniteOrdDivisor C hregular f q : ℤ) : ℝ) *
              actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w +
        RR.primeGenericDegree C hregular hdim p *
          ∑ w : InfinitePlace K, (w.mult : ℝ) * arakelovPrincipalFibreCoeff C hSmooth P A f w := by
  have hne : ∀ q ∈ (actualRRFiniteOrdDivisor C hregular f).support, p ≠ q :=
    fun q hq h => hpf (h ▸ hq)
  have hrow : ∀ q : (actualRRFiniteOrdDivisor C hregular f).support,
      ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) * κ p q.1 =
        ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
            actualRRDistinctPrimeFiniteIntersection C hdim p q.1 (fun h => hpf (h ▸ q.2)) +
          ∑ w : InfinitePlace K, (w.mult : ℝ) *
            (((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
              actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q.1 w) := by
    intro q
    simp only [actualRRPrimeIntersectionKernel, dif_neg (hne q.1 q.2), mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun w _ => ?_)
    ring
  unfold arakelovPrincipalRow
  rw [Finsupp.sum, ← Finset.sum_attach (actualRRFiniteOrdDivisor C hregular f).support
    (fun q => ((actualRRFiniteOrdDivisor C hregular f q : ℤ) : ℝ) * κ p q),
    Finset.sum_congr rfl fun q _ => hrow q, Finset.sum_add_distrib, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_attach _ (fun q => (w.mult : ℝ) *
    (((actualRRFiniteOrdDivisor C hregular f q : ℤ) : ℝ) *
      actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w))

variable (C hregular hdim hSmooth P A hConnected) in
/-- **The obstruction Prop (horizontal generators).** For every horizontal prime `p`:
`Σ_q ord_q(f) κ(p,q) + deg p · Σ_w ε_w c_w(f) = 0`. (Green's expansion of `log |f|_w`, i.e. the
archimedean integration by parts, plus the finite computation along `p` and the product formula
on `K(p)`.) -/
def ArakelovPrincipalHorizontalBalance (f : C.X.functionFieldˣ) : Prop :=
  ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
    (actualRRFiniteOrdDivisor C hregular f).sum (fun q a => (a : ℝ) * κ p q) +
      RR.primeGenericDegree C hregular hdim p *
        ∑ w : InfinitePlace K, (w.mult : ℝ) * arakelovPrincipalFibreCoeff C hSmooth P A f w = 0

/-- **Generator `p` horizontal**, given the balance. -/
theorem arakelovPrincipal_pair_horizontal
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hbal : ArakelovPrincipalHorizontalBalance C hregular hdim hSmooth P A hConnected f)
    (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f)
      (finitePrime (RR.Prime C) (InfinitePlace K) p) = 0 := by
  rw [arakelovPrincipal_pair_finitePrime]
  exact hbal p hp

/-- **M5b: `(div̂ f, D) = 0` for every divisor `D`**, for every Arakelov pairing (in particular
`actualRRIntersection`), given the horizontal balance. -/
theorem arakelovPrincipal_pair_eq_zero
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hbal : ArakelovPrincipalHorizontalBalance C hregular hdim hSmooth P A hConnected f)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 := by
  refine arakelovPrincipal_pair_eq_zero_of_generators S _ (fun p => ?_)
    (arakelovPrincipal_pair_infiniteFibre S f) D
  by_cases hp : (C.f p.1).asIdeal = ⊥
  · exact arakelovPrincipal_pair_horizontal S f hbal p hp
  · exact arakelovPrincipal_pair_vertical S f p hp

theorem arakelovPrincipal_pair_eq_zero_right
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hbal : ArakelovPrincipalHorizontalBalance C hregular hdim hSmooth P A hConnected f)
    (D : RR.Divisor C) :
    S.pair D (arakelovPrincipal C hregular hSmooth P A f) = 0 := by
  rw [S.symm]
  exact arakelovPrincipal_pair_eq_zero S f hbal D

/-- The balance is exactly what remains: it is equivalent to `(div̂ f, D) = 0` for all `D`. -/
theorem arakelovPrincipal_pair_eq_zero_iff
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ) :
    (∀ D : RR.Divisor C, S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0) ↔
      ArakelovPrincipalHorizontalBalance C hregular hdim hSmooth P A hConnected f := by
  refine ⟨fun h p _ => ?_, fun hbal D => arakelovPrincipal_pair_eq_zero S f hbal D⟩
  have := h (finitePrime (RR.Prime C) (InfinitePlace K) p)
  rwa [arakelovPrincipal_pair_finitePrime] at this

/-- The same for the built `actualRRIntersection`. -/
theorem arakelovPrincipal_actualIntersection_eq_zero
    (f : C.X.functionFieldˣ)
    (hbal : ArakelovPrincipalHorizontalBalance C hregular hdim hSmooth P A hConnected f)
    (D : RR.Divisor C) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair
      (arakelovPrincipal C hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected)
    f hbal D

/-! ### Refinement of the balance off the support of `div f` -/

variable (C hregular hdim) in
/-- `Σ_{y ∈ p_w} log |f|_w(y)` over the ordered complex points of a horizontal prime `p`. -/
def arakelovPrincipalPointLogSum (f : C.X.functionFieldˣ) (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal = ⊥) (w : InfinitePlace K) : ℝ :=
  letI : IsIntegral (RR.horizontalCartier C hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C hregular hdim p hp
  ((primeHorizontalOrderedPoints C (RR.horizontalCartier C hregular hdim p hp) w.embedding).map
    fun y => arakelovLogAbs C w.embedding (f : C.X.functionField) y).sum

variable (C hregular hdim hSmooth P A hConnected) in
/-- **Green's expansion of `log |f|_w` along a horizontal prime** (the archimedean integration
by parts), summed over the points `y ∈ p_w`: off the support of `div f`,
`Σ_q ord_q(f) Σ_{x∈p_w, y∈q_w} g_w(x,y) + deg p · c_w(f) = −Σ_{y∈p_w} log |f|_w(y)`.
(Pointwise it is `log |f|_w = Σ_q ord_q(f) Σ_{x∈q_w} log G_w(x,·) − c_w(f)`; the summed form
also uses `#p_w = deg p`.) -/
def ArakelovPrincipalGreenExpansion (f : C.X.functionFieldˣ) : Prop :=
  ∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥),
    p ∉ (actualRRFiniteOrdDivisor C hregular f).support → ∀ w : InfinitePlace K,
      ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support,
          ((actualRRFiniteOrdDivisor C hregular f q : ℤ) : ℝ) *
            actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w +
        RR.primeGenericDegree C hregular hdim p * arakelovPrincipalFibreCoeff C hSmooth P A f w =
      -arakelovPrincipalPointLogSum C hregular hdim f p hp w

variable (C hregular hdim) in
/-- **The finite part and the product formula on `K(p)`**: off the support of `div f`, the
finite Cartier lengths of `div f` along a horizontal prime `p` give
`Σ_q ord_q(f)·(p,q)_fin = −Σ_{v finite} log |f|_p|_v = Σ_w ε_w Σ_{y∈p_w} log |f|_w(y)`. -/
def ArakelovPrincipalFiniteProduct (f : C.X.functionFieldˣ) : Prop :=
  ∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support),
      ∑ q ∈ (actualRRFiniteOrdDivisor C hregular f).support.attach,
          ((actualRRFiniteOrdDivisor C hregular f q.1 : ℤ) : ℝ) *
            actualRRDistinctPrimeFiniteIntersection C hdim p q.1 (fun h => hpf (h ▸ q.2)) =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * arakelovPrincipalPointLogSum C hregular hdim f p hp w

/-- Off the support of `div f`, the horizontal row vanishes given Green's expansion and the
finite product formula. -/
theorem arakelovPrincipalRow_eq_zero_of_not_mem
    (f : C.X.functionFieldˣ)
    (hG : ArakelovPrincipalGreenExpansion C hregular hdim hSmooth P A hConnected f)
    (hF : ArakelovPrincipalFiniteProduct C hregular hdim f)
    (p : RR.Prime C) (hp : (C.f p.1).asIdeal = ⊥)
    (hpf : p ∉ (actualRRFiniteOrdDivisor C hregular f).support) :
    arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0 := by
  rw [arakelovPrincipalRow_split f p hpf, hF p hp hpf, add_assoc, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  have h := hG p hp hpf w
  linear_combination (w.mult : ℝ) * h

/-- **M5b from the three named inputs**: Green's expansion and the finite product formula
off the support, and the balance at the horizontal primes in the support of `div f`. -/
theorem arakelovPrincipal_pair_eq_zero_of_parts
    (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ)
    (hG : ArakelovPrincipalGreenExpansion C hregular hdim hSmooth P A hConnected f)
    (hF : ArakelovPrincipalFiniteProduct C hregular hdim f)
    (hS : ∀ p : RR.Prime C, (C.f p.1).asIdeal = ⊥ →
      p ∈ (actualRRFiniteOrdDivisor C hregular f).support →
        arakelovPrincipalRow C hregular hdim hSmooth P A hConnected f p = 0)
    (D : RR.Divisor C) :
    S.pair (arakelovPrincipal C hregular hSmooth P A f) D = 0 := by
  refine arakelovPrincipal_pair_eq_zero S f (fun p hp => ?_) D
  by_cases hpf : p ∈ (actualRRFiniteOrdDivisor C hregular f).support
  · exact hS p hp hpf
  · exact arakelovPrincipalRow_eq_zero_of_not_mem f hG hF p hp hpf

end Pairing

end ArithCoh.Faltings.RR
