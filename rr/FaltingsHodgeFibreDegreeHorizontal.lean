import FaltingsHodgeFibreDegree
import FaltingsArakelovPrincipalNormFormula
import FaltingsRRActualRestrictionDegree

/-! # Conservation of number: `(F_v, q) = log N(v)·deg q` for horizontal `q`, and the fibre degree

Faltings 1984, p.408 (used in Theorem 4(d)): for the ACTUAL fibre
`F_v = RR.actualRRFibreHodgeInput X.C₀ X.regular X.dim v` and a horizontal prime `q`,
`(F_v, q) = log N(v) · deg q`.

Proof (the constant case `f = ϖ` of the M5b finite norm formula). Some power `v^k = (ϖ)` is
principal (`RR.actualRRFibre_exists_classPower`), and `div ϖ = k·F_v`
(`RR.actualRRFiniteOrdDivisor_classPower`). Since `q` is horizontal it is not in the support,
so the finite norm formula `RR.arakelovPrincipalFiniteNormFormula_holds` at `q` reads
`k·Σ_C a_C (q, C)_fin = −log ∏_{w finite} ‖N_{K(q)/K}(ϖ|_q)‖_w`. The restriction of the
constant `ϖ` to `q` is `ϖ ∈ K ⊆ K(q)` (`RR.arakelovPrimeRestriction_const`), so the norm is
`ϖ^d`, `d = [K(q):K] = deg q` (`faltingsHodgeFDH_degree`), and the product formula gives
`−log ∏_{w finite}‖ϖ^d‖_w = d·log |N_{K/ℚ} ϖ| = d·k·log N(v)`. The pairing of a vertical
component with `q` is the finite Cartier intersection (no Green term on vertical primes).

* `faltingsHodgeActualFibre_pair_horizontal`: the horizontal identity;
* **`faltingsHodgeFibreDegreeActual_holds N X : FaltingsHodgeFibreDegreeActual N X`** (with the
  reduction `faltingsHodgeFibreDegree_iff_horizontal`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ArithCoh.Archimedean ArithCoh.DRR.Divisor
open ArithCoh.Curves ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge
open scoped Classical BigOperators

local macro "hfdhIntersection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "hfdhRestriction%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualRestrictionDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RR

section Const
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

attribute [local instance] coordinateAlgebra
local instance hfdhGenericField : Field (primeHorizontalGenericField C E) :=
  primeHorizontalGenericField_field C E

omit [IsIntegral C.X] in
/-- `Spec L → X → Spec 𝓞_K` is `Spec L → Spec K → Spec 𝓞_K`. -/
theorem arakelovPrimeGenericMap_comp_structure :
    arakelovPrimeGenericMap C E ≫ C.f =
      Spec.map (CommRingCat.ofHom (algebraMap K (primeHorizontalGenericField C E))) ≫
        genericBaseMap K := by
  have h1 := primeHorizontalGenericAffineIso_structure C E
  rw [← Iso.eq_inv_comp] at h1
  unfold arakelovPrimeGenericMap
  rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc, ← h1]

/-- **The restriction of a constant** `b ∈ 𝓞_K` to a horizontal prime is `b ∈ K ⊆ L`. -/
theorem arakelovPrimeRestriction_const (b : 𝓞 K) :
    arakelovPrimeRestriction C E (actualRRConst C b) =
      algebraMap K (primeHorizontalGenericField C E) (algebraMap (𝓞 K) K b) := by
  have hs := actualRRConst_eq_algebraMap C (arakelovPrimeGenericCenter C E) b
  have hex : ∃ s : C.X.presheaf.stalk (arakelovPrimeGenericCenter C E),
      algebraMap _ C.X.functionField s = actualRRConst C b := ⟨_, hs.symm⟩
  unfold arakelovPrimeRestriction
  rw [dif_pos hex, arakelovStalk_eq_of_algebraMap_eq _ _ (hex.choose_spec.trans hs)]
  have key : (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ C.f.appTop ≫
      (arakelovPrimeGenericMap C E).appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (primeHorizontalGenericField C E))).hom =
      CommRingCat.ofHom (algebraMap (𝓞 K) K) ≫
        CommRingCat.ofHom (algebraMap K (primeHorizontalGenericField C E)) := by
    rw [← Category.assoc C.f.appTop, ← Scheme.Hom.comp_appTop,
      arakelovPrimeGenericMap_comp_structure, Scheme.Hom.comp_appTop, genericBaseMap,
      Category.assoc, Scheme.ΓSpecIso_naturality, Scheme.ΓSpecIso_naturality_assoc,
      Iso.inv_hom_id_assoc]
  have hρ : (arakelovPrimeStalkToField C E).hom
      ((C.X.presheaf.germ ⊤ (arakelovPrimeGenericCenter C E) trivial).hom
        (actualRRBaseConst C b)) =
      ((Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv ≫ C.f.appTop ≫
        (arakelovPrimeGenericMap C E).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of (primeHorizontalGenericField C E))).hom).hom b := by
    change ((C.X.presheaf.germ ⊤ (arakelovPrimeGenericMap C E (IsLocalRing.closedPoint _))
        trivial ≫ Scheme.stalkClosedPointTo (arakelovPrimeGenericMap C E)).hom
          (actualRRBaseConst C b)) = _
    rw [normGerm_top_stalkClosedPointTo]
    rfl
  rw [hρ, key]
  rfl

end Const

end ArithCoh.Faltings.RR

namespace ArithCoh.Faltings.HodgeIndex

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance faltingsHodgeFDHTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

local notation "fp" => finitePrime (RR.Prime X.C₀) (InfinitePlace K)

/-- The generic degree of a horizontal prime is `[K(q) : K]`. -/
theorem faltingsHodgeFDH_degree (q : RR.Prime X.C₀) (hq : (X.C₀.f q.1).asIdeal = ⊥) :
    letI : IsIntegral (RR.horizontalCartier X.C₀ X.regular X.dim q hq).D :=
      RR.horizontalCartier_isIntegral X.C₀ X.regular X.dim q hq
    letI := primeHorizontalGenericField_field X.C₀ (RR.horizontalCartier X.C₀ X.regular X.dim q hq)
    RR.primeGenericDegree X.C₀ X.regular X.dim q =
      (Module.finrank K (primeHorizontalGenericField X.C₀
        (RR.horizontalCartier X.C₀ X.regular X.dim q hq)) : ℝ) := by
  letI : IsIntegral (RR.horizontalCartier X.C₀ X.regular X.dim q hq).D :=
    RR.horizontalCartier_isIntegral X.C₀ X.regular X.dim q hq
  letI := primeHorizontalGenericField_field X.C₀ (RR.horizontalCartier X.C₀ X.regular X.dim q hq)
  letI := primeHorizontalGenericField_finite X.C₀ (RR.horizontalCartier X.C₀ X.regular X.dim q hq)
  letI := primeHorizontalGenericField_separable X.C₀
    (RR.horizontalCartier X.C₀ X.regular X.dim q hq)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [RR.primeGenericDegree_eq_unitRank X.C₀ X.regular X.dim q hq,
    (hfdhRestriction% actualRRRestrictionUnit_rank_card) X.C₀ _ w.embedding,
    primeHorizontalPointIndex_card K _ w.embedding]

/-- `−log ∏_{w finite} ‖ϖ^d‖_w = d·k·log N(v)` for `(ϖ) = v^k`. -/
theorem faltingsHodgeFDH_mass (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) (π : 𝓞 K)
    (hπ : Ideal.span {π} = v.asIdeal ^ k) (hπ0 : π ≠ 0) (d : ℕ) :
    -Real.log (principalFiniteMass ((algebraMap (𝓞 K) K π) ^ d)) =
      (d : ℝ) * ((k : ℝ) * Real.log (Ideal.absNorm v.asIdeal : ℝ)) := by
  have hx0 : (algebraMap (𝓞 K) K π) ^ d ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hπ0)
  have hprod := principalMass_mul_eq_one hx0
  have harch : principalArchimedeanMass ((algebraMap (𝓞 K) K π) ^ d) =
      ((Ideal.absNorm v.asIdeal : ℝ) ^ k) ^ d := by
    have h1 := Ideal.absNorm_span_singleton π
    rw [hπ, map_pow] at h1
    have h2 : ((Algebra.norm ℤ π : ℤ) : ℚ) = Algebra.norm ℚ (algebraMap (𝓞 K) K π) :=
      Algebra.coe_norm_int π
    have hn : ((|Algebra.norm ℚ (algebraMap (𝓞 K) K π)| : ℚ) : ℝ) =
        (Ideal.absNorm v.asIdeal : ℝ) ^ k := by
      rw [← h2, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Rat.cast_natCast, ← h1,
        Nat.cast_pow]
    unfold principalArchimedeanMass
    rw [InfinitePlace.prod_eq_abs_norm, map_pow, abs_pow, Rat.cast_pow, hn]
  have hA : 0 < principalArchimedeanMass ((algebraMap (𝓞 K) K π) ^ d) := by
    rw [harch]
    have : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot)
    positivity
  have hM : principalFiniteMass ((algebraMap (𝓞 K) K π) ^ d) =
      (principalArchimedeanMass ((algebraMap (𝓞 K) K π) ^ d))⁻¹ :=
    eq_inv_of_mul_eq_one_right hprod
  rw [hM, Real.log_inv, neg_neg, harch, Real.log_pow, Real.log_pow]

/-- **Conservation of number**: `(F_v, q) = log N(v) · deg q` for the actual fibre `F_v` and a
horizontal prime `q`. -/
theorem faltingsHodgeActualFibre_pair_horizontal (v : HeightOneSpectrum (𝓞 K))
    (q : RR.Prime X.C₀) (hq : (X.C₀.f q.1).asIdeal = ⊥) :
    (faltingsModuliPairing N X).pair (faltingsHodgeActualFibre X v).fibre (fp q) =
      Real.log (Ideal.absNorm v.asIdeal : ℝ) * RR.primeGenericDegree X.C₀ X.regular X.dim q := by
  let SA := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
    X.connected
  let I := faltingsModuliPairing N X
  let Fd := RR.actualRRFibreDivisor X.C₀ X.regular v
  let J : RR.Prime X.C₀ → ℝ := fun c =>
    if h : q ≠ c then actualRRDistinctPrimeFiniteIntersection X.C₀ X.dim q c h else 0
  have hqv : ∀ c ∈ Fd.1.support, q ≠ c := by
    intro c hc hqc
    have := (RR.actualRRFibreDivisor_mem_support_iff X.C₀ X.regular v c).mp hc
    rw [← hqc, hq] at this
    exact v.ne_bot this.symm
  -- the left side as a finite sum
  have hL : I.pair Fd (fp q) = Fd.1.sum (fun c n => (n : ℝ) * J c) := by
    let φ : RR.Divisor X.C₀ →+ ℝ :=
      AddMonoidHom.mk' (fun a => I.pair a (fp q)) (fun a b => I.add_left a b _)
    have h := ArithCoh.Deligne.FRR.frrHFD_finite_of_primes φ (fun c => I.pair (fp c) (fp q)) 1
      (fun c => (one_mul _).symm) Fd.1
    rw [one_mul] at h
    have hFd : Fd = (Fd.1, 0) := Prod.ext rfl (RR.actualRRFibreDivisor_infinite X.C₀ X.regular v)
    calc I.pair Fd (fp q) = φ (Fd.1, 0) := by
          change I.pair Fd (fp q) = I.pair (Fd.1, 0) (fp q)
          rw [← hFd]
      _ = _ := by
          rw [h]
          unfold ArithCoh.Deligne.FRR.frrHFDDeg
          refine Finsupp.sum_congr fun c hc => ?_
          have hc0 := RR.actualRRFibreDivisor_vertical X.C₀ X.regular v c hc
          have hqc := hqv c hc
          congr 1
          change I.pair (fp c) (fp q) = J c
          rw [show I.pair (fp c) (fp q) = _ from
            faltingsHodge_pair_vertical_ne SA c q hc0 hqc.symm]
          simp only [J, dif_pos hqc]
          exact (hfdhIntersection% actualRRDistinctPrimeFiniteIntersection_symm) X.C₀ X.dim c q
            hqc.symm
  -- the constant `ϖ` with `(ϖ) = v^k`
  obtain ⟨k, π, hk, hπ⟩ := RR.actualRRFibre_exists_classPower v
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.mpr rfl] at hπ
    exact pow_ne_zero k v.ne_bot hπ.symm
  let f := RR.actualRRConstUnit X.C₀ π hπ0
  have hord := RR.actualRRFiniteOrdDivisor_classPower X.C₀ X.regular v k π hπ hπ0
  have hqf : q ∉ (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).support := by
    rw [hord, Finsupp.mem_support_iff, Finsupp.smul_apply, smul_eq_mul, not_not,
      RR.actualRRFibreDivisor_apply, if_neg (by rw [hq]; exact fun h => v.ne_bot h.symm),
      mul_zero]
  letI : IsIntegral (RR.horizontalCartier X.C₀ X.regular X.dim q hq).D :=
    RR.horizontalCartier_isIntegral X.C₀ X.regular X.dim q hq
  letI := primeHorizontalGenericField_field X.C₀ (RR.horizontalCartier X.C₀ X.regular X.dim q hq)
  have hN : ∑ c ∈ (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).support.attach,
        ((RR.actualRRFiniteOrdDivisor X.C₀ X.regular f c.1 : ℤ) : ℝ) *
          actualRRDistinctPrimeFiniteIntersection X.C₀ X.dim q c.1 (fun h => hqf (h ▸ c.2)) =
      -Real.log (principalFiniteMass (Algebra.norm K
        (RR.arakelovPrimeRestriction X.C₀ (RR.horizontalCartier X.C₀ X.regular X.dim q hq)
          (f : X.C₀.X.functionField)))) :=
    RR.arakelovPrincipalFiniteNormFormula_holds X.C₀ X.regular X.dim f q hq hqf
  have hfv : (f : X.C₀.X.functionField) = RR.actualRRConst X.C₀ π := rfl
  rw [hfv, RR.arakelovPrimeRestriction_const, Algebra.norm_algebraMap,
    faltingsHodgeFDH_mass v k π hπ hπ0] at hN
  -- the left side of the norm formula
  have hLN : ∑ c ∈ (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).support.attach,
        ((RR.actualRRFiniteOrdDivisor X.C₀ X.regular f c.1 : ℤ) : ℝ) *
          actualRRDistinctPrimeFiniteIntersection X.C₀ X.dim q c.1 (fun h => hqf (h ▸ c.2)) =
      (k : ℝ) * Fd.1.sum (fun c n => (n : ℝ) * J c) := by
    have h1 : ∑ c ∈ (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).support.attach,
          ((RR.actualRRFiniteOrdDivisor X.C₀ X.regular f c.1 : ℤ) : ℝ) *
            actualRRDistinctPrimeFiniteIntersection X.C₀ X.dim q c.1 (fun h => hqf (h ▸ c.2)) =
        ∑ c ∈ (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).support.attach,
          ((RR.actualRRFiniteOrdDivisor X.C₀ X.regular f c.1 : ℤ) : ℝ) * J c.1 := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have hqc : q ≠ c.1 := fun h => hqf (h ▸ c.2)
      simp only [J, dif_pos hqc]
    rw [h1, Finset.sum_attach (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).support
      (fun c => ((RR.actualRRFiniteOrdDivisor X.C₀ X.regular f c : ℤ) : ℝ) * J c)]
    change (RR.actualRRFiniteOrdDivisor X.C₀ X.regular f).sum (fun c n => (n : ℝ) * J c) = _
    rw [hord, Finsupp.sum_smul_index' (fun c => by simp only [Int.cast_zero, zero_mul]),
      Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [smul_eq_mul, Int.cast_mul, Int.cast_natCast]; ring
  rw [hLN] at hN
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hsum : Fd.1.sum (fun c n => (n : ℝ) * J c) =
      (Module.finrank K (primeHorizontalGenericField X.C₀
        (RR.horizontalCartier X.C₀ X.regular X.dim q hq)) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    apply mul_left_cancel₀ hk0
    rw [hN]; ring
  rw [RR.actualRRFibreHodgeInput_fibre, hL, hsum, faltingsHodgeFDH_degree X q hq]
  ring

/-- **The fibre degree for the actual fibres** (Faltings p.408, conservation of number):
`(F_v, D) = log N(v) · deg D_K` for every finite place `v` and every Arakelov divisor `D`. -/
theorem faltingsHodgeFibreDegreeActual_holds : FaltingsHodgeFibreDegreeActual N X :=
  (faltingsHodgeFibreDegree_iff_horizontal N X (faltingsHodgeActualFibre X)).mpr
    fun v q hq => faltingsHodgeActualFibre_pair_horizontal N X v q hq

end ArithCoh.Faltings.HodgeIndex
