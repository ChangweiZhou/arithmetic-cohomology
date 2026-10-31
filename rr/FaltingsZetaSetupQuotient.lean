import FaltingsIfaceZeta

/-! # Z02: effective divisors modulo (−2)-curves, the weight `⟨L, D⟩`, and `ζ(L, d, s)`

Faltings 1984, §8, p.420 [p✓]:
`ζ(L, d, s) = Σ_{D = D_f ≥ 0 / ∼, deg D = d} exp(−s⟨L, D⟩)`, "the sum is over all positive finite
Arakelov divisors of degree `d`, modulo the −2-curves".

Everything is built on A01 (`actualRRFibreDivisor`), A04 (the actual pairing, through the d1
instance `ArakelovPairingSpec.actual`) and the d10 interface `FaltingsZetaSetup`
(rr/FaltingsIfaceZeta.lean).

## Definitions

* `faltingsZetaHeight L : (RR.Prime C →₀ ℤ) →+ ℝ`, `d ↦ ⟨L, d⟩` on finite divisors.
* `faltingsZetaMinusTwoSet L`: the components `c` of the full fibres `F_𝔭` (A01) with
  `⟨L, c⟩ = 0` (under d10 these are exactly the (−2)-curves: `FaltingsZetaSetup.minusTwoCurve`);
  `faltingsZetaMinusTwoLattice L`: the finite divisors supported on them.
* `FaltingsZetaClass L`: finite divisors modulo the (−2)-curves.
* `faltingsZetaClassHeight L`, `faltingsZetaClassDegree`: the weight `⟨L, ·⟩` and the generic degree
  on the quotient.
* `faltingsZetaEffectiveMonoid L`: the effective-divisor monoid modulo (−2)-curves;
  `faltingsZetaEffectiveClasses L n`: its elements of degree `n`.
* `faltingsZeta L n s := Σ' x, exp(−s ⟨L, x⟩)` over `faltingsZetaEffectiveClasses L n` (a `tsum`;
  its convergence for `Re s > s₀` is Theorem 8, Z13, not claimed here).

## Main statements

* **Well-definedness of the weight on the quotient**: `faltingsZetaHeight_eq_zero_of_mem`
  (`⟨L, e⟩ = 0` on the (−2)-lattice), `faltingsZetaHeight_eq_of_mk_eq`; the same for the degree
  (`faltingsZetaDegree_eq_zero_of_mem`, `faltingsZetaDegree_eq_of_mk_eq`), and
  `mem_faltingsZetaEffectiveClasses_iff`: a class lies in degree `n` iff it has an effective
  representative of degree `n`.
* Under d10: `faltingsZetaClassHeight_nonneg` (the weights are `≥ 0`) and
  `faltingsZeta_term_norm_le_one` (each term has norm `≤ 1` for `Re s ≥ 0`).
* **Integrality of the vertical weights** (no hypothesis): for a vertical prime `c` over `𝔭`,
  `⟨L, c⟩ ∈ ℤ · log N𝔭` (`faltingsZeta_pair_vertical_mem_zmultiples`). Ingredients: points of `c`
  lie over `𝔭` (`faltingsZeta_base_eq_of_mem_closure`), and `log #κ(x) ∈ ℕ · log N𝔭` for every
  point `x` over `𝔭` (`faltingsZeta_log_residueCard_mem`), because `κ(x)` is a vector space over
  `O_K/𝔭` (an infinite one has `Nat.card = 0` and contributes `log 0 = 0`).
* **Local finiteness** (under d10, using only `pos`):
  `faltingsZeta_vertical_locallyFinite`: for every `T`, only finitely many classes of effective
  vertical divisors `V` have `⟨L, V⟩ ≤ T`; `faltingsZeta_locallyFinite_fixedPart`: for every fixed
  finite divisor `H` (the flat part of `D = H + V`), only finitely many classes `[H + V]`,
  `V ≥ 0` vertical, have `⟨L, H + V⟩ ≤ T`. The proof: `⟨L, c⟩ > 0` forces `⟨L, c⟩ ≥ log N𝔭`, so
  only the finitely many components over places with `N𝔭 ≤ e^T` and multiplicities
  `≤ T / log 2` occur, and components with `⟨L, c⟩ = 0` are divided out.

## Scope

The finiteness over the flat parts `H` (finitely many classes of degree `d` with `⟨L, D⟩ ≤ T`)
is the arithmetic part of Theorem 8: it needs the lattice of sections of Z04–Z06 and is not
claimed here.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Zeta

/-! ### Residue fields over a finite field -/

/-- `log #V ∈ ℤ · log #F` for every vector space `V` over a finite field `F` (an infinite `V` has
`Nat.card V = 0`). -/
theorem faltingsZeta_log_card_mem_zmultiples (F V : Type*) [Field F] [Finite F]
    [AddCommGroup V] [Module F V] :
    Real.log (Nat.card V : ℝ) ∈ AddSubgroup.zmultiples (Real.log (Nat.card F : ℝ)) := by
  by_cases hV : Finite V
  · haveI := Fintype.ofFinite F
    haveI := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := F) (V := V), Nat.cast_pow, Real.log_pow]
    exact AddSubgroup.mem_zmultiples_iff.mpr
      ⟨(Module.finrank F V : ℤ), by rw [natCast_zsmul, nsmul_eq_mul]⟩
  · rw [not_finite_iff_infinite] at hV
    rw [Nat.card_eq_zero_of_infinite (α := V), Nat.cast_zero, Real.log_zero]
    exact zero_mem _

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- `0 < log N𝔭` for the place below a vertical prime. -/
theorem faltingsZeta_log_norm_pos (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    0 < Real.log (Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal : ℝ) := by
  apply Real.log_pos
  have h0 : Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal ≠ 0 :=
    fun h => (faltingsZetaPlace C c hc).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal ≠ 1 :=
    fun h => (faltingsZetaPlace C c hc).isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 1 < Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal := by omega
  exact_mod_cast h2

/-- `log 2 ≤ log N𝔭`. -/
theorem faltingsZeta_log_two_le_log_norm (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    Real.log 2 ≤ Real.log (Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal : ℝ) := by
  have h0 : Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal ≠ 0 :=
    fun h => (faltingsZetaPlace C c hc).ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal ≠ 1 :=
    fun h => (faltingsZetaPlace C c hc).isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal := by omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h2)

/-- Every point in the closure of a vertical prime `c` lies over the place of `c`. -/
theorem faltingsZeta_base_eq_of_mem_closure (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥)
    (x : C.X) (hx : x ∈ closure ({c.1} : Set C.X)) :
    (C.f x).asIdeal = (C.f c.1).asIdeal := by
  have hsp : c.1 ⤳ x := specializes_iff_mem_closure.mpr hx
  have hsp' : C.f c.1 ⤳ C.f x := hsp.map C.f.continuous
  have hle : (C.f c.1).asIdeal ≤ (C.f x).asIdeal :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr hsp'
  exact ((faltingsZetaPlace C c hc).isMaximal.eq_of_le (C.f x).isPrime.ne_top hle).symm

/-- **`log #κ(x) ∈ ℕ·log N𝔭`**: for a point `x` over the place of a vertical prime `c`, the
residue field `κ(x)` is a vector space over `O_K/𝔭`. -/
theorem faltingsZeta_log_residueCard_mem (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥)
    (x : C.X) (hx : (C.f x).asIdeal = (C.f c.1).asIdeal) :
    Real.log (Nat.card (C.X.presheaf.stalk x ⧸
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) : ℝ) ∈
      AddSubgroup.zmultiples
        (Real.log (Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal : ℝ)) := by
  set I := (faltingsZetaPlace C c hc).asIdeal with hI
  haveI : I.IsMaximal := (faltingsZetaPlace C c hc).isMaximal
  letI : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  haveI : Finite (𝓞 K ⧸ I) :=
    (Ideal.absNorm_ne_zero_iff I).mp
      (fun h => (faltingsZetaPlace C c hc).ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  let φ : 𝓞 K →+* C.X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (C.X.presheaf.stalk x) :=
    (Ideal.Quotient.mk _).comp ((C.X.presheaf.germ ⊤ x trivial).hom.comp (RR.actualRRBaseConst C))
  have hφ : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    have ha' : a ∈ (C.f x).asIdeal := by rw [hx]; exact ha
    have hnu : ¬ IsUnit (C.X.presheaf.germ ⊤ x trivial (RR.actualRRBaseConst C a)) :=
      fun hu => (RR.actualRRBaseConst_isUnit_germ_iff C x a).mp hu ha'
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
  let ψ := Ideal.Quotient.lift I φ hφ
  letI : Module (𝓞 K ⧸ I) (C.X.presheaf.stalk x ⧸ IsLocalRing.maximalIdeal (C.X.presheaf.stalk x)) :=
    ψ.toModule
  have hcard : (Ideal.absNorm I : ℝ) = (Nat.card (𝓞 K ⧸ I) : ℝ) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rw [hcard]
  exact faltingsZeta_log_card_mem_zmultiples (𝓞 K ⧸ I) _

/-- The effective finite divisors `D_f ≥ 0`. -/
def faltingsZetaEffectiveCone : AddSubmonoid (RR.Prime C →₀ ℤ) where
  carrier := {d | 0 ≤ d}
  add_mem' := fun {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) => show 0 ≤ a + b from add_nonneg ha hb
  zero_mem' := show (0 : RR.Prime C →₀ ℤ) ≤ 0 from le_refl _

theorem mem_faltingsZetaEffectiveCone (d : RR.Prime C →₀ ℤ) :
    d ∈ faltingsZetaEffectiveCone C ↔ 0 ≤ d := Iff.rfl

section Integral
variable [IsIntegral C.X]
variable
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsZetaSetupQuotientTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

local notation "Sz" => ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected
local notation "κz" => actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected
local notation "PrimeZ" => RR.Prime C
local notation "PlaceZ" => InfinitePlace K

/-! ### Integrality of the vertical weights -/

/-- **The prime kernel against a vertical prime** is an integral multiple of `log N𝔭`: the
self-intersection is a `κ(𝔭)`-degree times `log N𝔭`, the finite intersection with another prime
is `Σ_x length · log #κ(x)` over points `x` over `𝔭`, and the Green term vanishes. -/
theorem faltingsZeta_kernel_mem_zmultiples (c : PrimeZ) (hc : (C.f c.1).asIdeal ≠ ⊥)
    (q : PrimeZ) :
    κz c q ∈ AddSubgroup.zmultiples
      (Real.log (Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal : ℝ)) := by
  unfold actualRRPrimeIntersectionKernel
  by_cases hcq : c = q
  · subst hcq
    rw [dif_pos rfl, dif_neg hc]
    unfold actualRRVerticalSelfRestrictionDegree
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨_, zsmul_eq_mul _ _⟩
  · rw [dif_neg hcq]
    refine add_mem ?_ ?_
    · unfold actualRRDistinctPrimeFiniteIntersection
      refine sum_mem fun x hx => ?_
      have hxc := (RR.distinctPrimeMeeting_support_mem C hdim c q hcq x hx).1
      have hres := faltingsZeta_log_residueCard_mem C c hc x
        (faltingsZeta_base_eq_of_mem_closure C c hc x hxc)
      rw [← nsmul_eq_mul]
      exact nsmul_mem hres _
    · refine sum_mem fun w _ => ?_
      have h0 : actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected c q w = 0 := by
        unfold actualRRPrimeGreenIntersection
        rw [dif_neg hc]
      rw [h0, mul_zero]
      exact zero_mem _

/-- **`⟨L, c⟩ ∈ ℤ · log N𝔭`** for every Arakelov divisor `L` and vertical prime `c` over `𝔭`. -/
theorem faltingsZeta_pair_vertical_mem_zmultiples (L : RR.Divisor C) (c : PrimeZ)
    (hc : (C.f c.1).asIdeal ≠ ⊥) :
    (Sz).pair L (finitePrime PrimeZ PlaceZ c) ∈ AddSubgroup.zmultiples
      (Real.log (Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal : ℝ)) := by
  rw [(Sz).symm, ArakelovPairingSpec.pair_eq_formula]
  show finiteKernelPair κz (Finsupp.single c 1) L.1 +
      finiteGenericDegree (RR.primeGenericDegree C hregular hdim) (Finsupp.single c 1) *
        archFibreMass L.2 +
      finiteGenericDegree (RR.primeGenericDegree C hregular hdim) L.1 *
        archFibreMass (K := K) 0 ∈ _
  rw [archFibreMass_zero, mul_zero, add_zero]
  have hdeg : finiteGenericDegree (RR.primeGenericDegree C hregular hdim)
      (Finsupp.single c 1) = 0 := by
    unfold finiteGenericDegree
    rw [Finsupp.sum_single_index (by simp), RR.primeGenericDegree_vertical C hregular hdim c hc,
      mul_zero]
  rw [hdeg, zero_mul, add_zero]
  unfold finiteKernelPair
  rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul]
  refine sum_mem fun q _ => ?_
  show (L.1 q : ℝ) * κz c q ∈ _
  rw [← zsmul_eq_mul]
  exact zsmul_mem (faltingsZeta_kernel_mem_zmultiples C hregular hdim hSmooth P A hConnected
    c hc q) _

/-- A positive vertical weight is at least `log N𝔭`. -/
theorem faltingsZeta_log_norm_le_pair (L : RR.Divisor C) (c : PrimeZ)
    (hc : (C.f c.1).asIdeal ≠ ⊥) (hpos : 0 < (Sz).pair L (finitePrime PrimeZ PlaceZ c)) :
    Real.log (Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal : ℝ) ≤
      (Sz).pair L (finitePrime PrimeZ PlaceZ c) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (faltingsZeta_pair_vertical_mem_zmultiples C hregular hdim hSmooth P A hConnected L c hc)
  have hlog := faltingsZeta_log_norm_pos C c hc
  rw [← hk, zsmul_eq_mul] at hpos ⊢
  have hk0 : (0 : ℝ) < k := (mul_pos_iff_of_pos_right hlog).mp hpos
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    exact_mod_cast this
  exact le_mul_of_one_le_left hlog.le hk1

/-! ### The weight on finite divisors -/

variable (L : RR.Divisor C)

/-- `d ↦ ⟨L, d⟩` on finite divisors. -/
def faltingsZetaHeight : (PrimeZ →₀ ℤ) →+ ℝ :=
  AddMonoidHom.mk' (fun d => (Sz).pair L (includeFinite PrimeZ PlaceZ d)) (fun a b => by
    have h : includeFinite PrimeZ PlaceZ (a + b) =
        includeFinite PrimeZ PlaceZ a + includeFinite PrimeZ PlaceZ b :=
      Prod.ext rfl (add_zero (0 : PlaceZ → ℝ)).symm
    simp only [h]
    exact (Sz).add_right _ _ _)

theorem faltingsZetaHeight_apply (d : PrimeZ →₀ ℤ) :
    faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d =
      (Sz).pair L (includeFinite PrimeZ PlaceZ d) := rfl

/-- `⟨L, d⟩ = Σ_c d_c ⟨L, c⟩`. -/
theorem faltingsZetaHeight_eq_sum (d : PrimeZ →₀ ℤ) :
    faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d =
      d.sum (fun c n => (n : ℝ) * (Sz).pair L (finitePrime PrimeZ PlaceZ c)) := by
  have hd : faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d =
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L
        (d.sum (fun c n => Finsupp.single c n)) := by
    rw [Finsupp.sum_single]
  rw [hd, map_finsuppSum]
  apply Finsupp.sum_congr
  intro c _
  rw [← Finsupp.smul_single_one, map_zsmul, zsmul_eq_mul]
  rfl

/-! ### The (−2)-lattice and the quotient -/

/-- The components of the full fibres (A01) perpendicular to `L`: the (−2)-curves. -/
def faltingsZetaMinusTwoSet : Set PrimeZ :=
  {c | ∃ 𝔭 : HeightOneSpectrum (𝓞 K), c ∈ (RR.actualRRFibreDivisor C hregular 𝔭).1.support ∧
    (Sz).pair L (finitePrime PrimeZ PlaceZ c) = 0}

/-- The (−2)-set is the set of vertical primes perpendicular to `L`. -/
theorem mem_faltingsZetaMinusTwoSet_iff (c : PrimeZ) :
    c ∈ faltingsZetaMinusTwoSet C hregular hdim hSmooth P A hConnected L ↔
      (C.f c.1).asIdeal ≠ ⊥ ∧ (Sz).pair L (finitePrime PrimeZ PlaceZ c) = 0 := by
  constructor
  · rintro ⟨𝔭, h𝔭, h0⟩
    exact ⟨RR.actualRRFibreDivisor_vertical C hregular 𝔭 c h𝔭, h0⟩
  · rintro ⟨hc, h0⟩
    exact ⟨faltingsZetaPlace C c hc, faltingsZeta_mem_fibre_support C hregular c hc, h0⟩

/-- Under d10 every member of the (−2)-set is a (−2)-curve (field `minus2`). -/
theorem FaltingsZetaSetup.minusTwoCurve
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (c : PrimeZ)
    (hc : c ∈ faltingsZetaMinusTwoSet C hregular hdim hSmooth P A hConnected L) :
    ∃ (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : c ∈ (RR.actualRRFibreDivisor C hregular 𝔭).1.support),
      FaltingsZetaMinusTwoCurve C hregular hdim hSmooth P A hConnected 𝔭 c
        (faltingsZetaFibre_base C hregular h𝔭) := by
  obtain ⟨𝔭, h𝔭, h0⟩ := hc
  exact ⟨𝔭, h𝔭, h.minus2 𝔭 c h𝔭 h0⟩

/-- The finite divisors supported on (−2)-curves. -/
def faltingsZetaMinusTwoLattice : AddSubgroup (PrimeZ →₀ ℤ) :=
  (Finsupp.supported ℤ ℤ (faltingsZetaMinusTwoSet C hregular hdim hSmooth P A hConnected L)).toAddSubgroup

theorem mem_faltingsZetaMinusTwoLattice_iff (e : PrimeZ →₀ ℤ) :
    e ∈ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L ↔
      ↑e.support ⊆ faltingsZetaMinusTwoSet C hregular hdim hSmooth P A hConnected L :=
  Finsupp.mem_supported ℤ e

/-- **`⟨L, e⟩ = 0` on the (−2)-lattice.** -/
theorem faltingsZetaHeight_eq_zero_of_mem (e : PrimeZ →₀ ℤ)
    (he : e ∈ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L) :
    faltingsZetaHeight C hregular hdim hSmooth P A hConnected L e = 0 := by
  rw [faltingsZetaHeight_eq_sum]
  apply Finset.sum_eq_zero
  intro c hc
  obtain ⟨𝔭, -, h0⟩ := (mem_faltingsZetaMinusTwoLattice_iff C hregular hdim hSmooth P A
    hConnected L e).mp he (Finset.mem_coe.mpr hc)
  show (e c : ℝ) * _ = 0
  rw [h0, mul_zero]

/-- The generic degree as an additive map. -/
def faltingsZetaDegreeHom : (PrimeZ →₀ ℤ) →+ ℝ :=
  finiteGenericDegreeHom (RR.primeGenericDegree C hregular hdim)

theorem faltingsZetaDegreeHom_apply (d : PrimeZ →₀ ℤ) :
    faltingsZetaDegreeHom C hregular hdim d = faltingsZetaDegree C hregular hdim d := rfl

/-- **The (−2)-curves are vertical, so they have generic degree `0`.** -/
theorem faltingsZetaDegree_eq_zero_of_mem (e : PrimeZ →₀ ℤ)
    (he : e ∈ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L) :
    faltingsZetaDegree C hregular hdim e = 0 := by
  unfold faltingsZetaDegree finiteGenericDegree
  apply Finset.sum_eq_zero
  intro c hc
  have hc' := (mem_faltingsZetaMinusTwoLattice_iff C hregular hdim hSmooth P A hConnected L e).mp
    he (Finset.mem_coe.mpr hc)
  show (e c : ℝ) * _ = 0
  rw [RR.primeGenericDegree_vertical C hregular hdim c
    ((mem_faltingsZetaMinusTwoSet_iff C hregular hdim hSmooth P A hConnected L c).mp hc').1,
    mul_zero]

/-- **Finite divisors modulo the (−2)-curves.** -/
abbrev FaltingsZetaClass : Type :=
  (PrimeZ →₀ ℤ) ⧸ faltingsZetaMinusTwoLattice C hregular hdim hSmooth P A hConnected L

/-- The weight `⟨L, ·⟩` on the quotient. -/
def faltingsZetaClassHeight :
    FaltingsZetaClass C hregular hdim hSmooth P A hConnected L →+ ℝ :=
  QuotientAddGroup.lift _ (faltingsZetaHeight C hregular hdim hSmooth P A hConnected L)
    (fun e he => (faltingsZetaHeight_eq_zero_of_mem C hregular hdim hSmooth P A hConnected L e he))

theorem faltingsZetaClassHeight_mk (d : PrimeZ →₀ ℤ) :
    faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L
        (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) =
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d := rfl

/-- **Well-definedness of the weight**: divisors with the same class have the same `⟨L, ·⟩`. -/
theorem faltingsZetaHeight_eq_of_mk_eq (d d' : PrimeZ →₀ ℤ)
    (h : (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) = d') :
    faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d =
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d' := by
  rw [← faltingsZetaClassHeight_mk, h, faltingsZetaClassHeight_mk]

/-- The generic degree on the quotient. -/
def faltingsZetaClassDegree :
    FaltingsZetaClass C hregular hdim hSmooth P A hConnected L →+ ℝ :=
  QuotientAddGroup.lift _ (faltingsZetaDegreeHom C hregular hdim)
    (fun e he => (faltingsZetaDegree_eq_zero_of_mem C hregular hdim hSmooth P A hConnected L e he))

theorem faltingsZetaClassDegree_mk (d : PrimeZ →₀ ℤ) :
    faltingsZetaClassDegree C hregular hdim hSmooth P A hConnected L
        (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) =
      faltingsZetaDegree C hregular hdim d := rfl

/-- Well-definedness of the degree. -/
theorem faltingsZetaDegree_eq_of_mk_eq (d d' : PrimeZ →₀ ℤ)
    (h : (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) = d') :
    faltingsZetaDegree C hregular hdim d = faltingsZetaDegree C hregular hdim d' := by
  rw [← faltingsZetaClassDegree_mk C hregular hdim hSmooth P A hConnected L, h,
    faltingsZetaClassDegree_mk]

/-! ### The effective monoid modulo (−2)-curves and `ζ(L, d, s)` -/

/-- **The effective-divisor monoid modulo the (−2)-curves.** -/
def faltingsZetaEffectiveMonoid :
    AddSubmonoid (FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) :=
  (faltingsZetaEffectiveCone C).map (QuotientAddGroup.mk' _)

/-- Its elements of degree `n`: the index set of `ζ(L, n, s)`. -/
def faltingsZetaEffectiveClasses (n : ℕ) :
    Set (FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) :=
  {x | x ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L ∧
    faltingsZetaClassDegree C hregular hdim hSmooth P A hConnected L x = n}

/-- A class has degree `n` and is effective iff it has an effective representative of degree `n`
(well-definedness of the index set). -/
theorem mem_faltingsZetaEffectiveClasses_iff (n : ℕ)
    (x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) :
    x ∈ faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n ↔
      ∃ d : PrimeZ →₀ ℤ, 0 ≤ d ∧ faltingsZetaDegree C hregular hdim d = n ∧
        (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) = x := by
  constructor
  · rintro ⟨⟨d, hd, rfl⟩, hn⟩
    exact ⟨d, (mem_faltingsZetaEffectiveCone C d).mp hd, hn, rfl⟩
  · rintro ⟨d, hd, hn, rfl⟩
    exact ⟨⟨d, (mem_faltingsZetaEffectiveCone C d).mpr hd, rfl⟩, hn⟩

/-- **Faltings' `ζ(L, d, s)`** (p.420): `Σ exp(−s⟨L, D⟩)` over the effective finite divisors of
degree `n` modulo the (−2)-curves. A `tsum`; convergence is Theorem 8 (Z13). -/
def faltingsZeta (n : ℕ) (s : ℂ) : ℂ :=
  ∑' x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n,
    Complex.exp (-s * (faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1 : ℂ))

/-- The norm of a term: `‖exp(−s⟨L, x⟩)‖ = exp(−Re s · ⟨L, x⟩)`. -/
theorem faltingsZeta_term_norm (s : ℂ)
    (x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) :
    ‖Complex.exp (-s * (faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x : ℂ))‖ =
      Real.exp (-s.re * faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re]

/-- Under d10 the weights of effective classes are `≥ 0`. -/
theorem faltingsZetaClassHeight_nonneg
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L)
    (hx : x ∈ faltingsZetaEffectiveMonoid C hregular hdim hSmooth P A hConnected L) :
    0 ≤ faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x := by
  obtain ⟨d, hd, rfl⟩ := hx
  exact h.pos _ ⟨(mem_faltingsZetaEffectiveCone C d).mp hd, le_refl _⟩

/-- Under d10, each term of `ζ(L, n, s)` has norm `≤ 1` for `Re s ≥ 0`. -/
theorem faltingsZeta_term_norm_le_one
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (n : ℕ) (s : ℂ)
    (hs : 0 ≤ s.re)
    (x : faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L n) :
    ‖Complex.exp (-s * (faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x.1 : ℂ))‖
      ≤ 1 := by
  rw [faltingsZeta_term_norm, Real.exp_le_one_iff]
  have := faltingsZetaClassHeight_nonneg C hregular hdim hSmooth P A hConnected L h x.1 x.2.1
  nlinarith

/-! ### Local finiteness -/

/-- Effective vertical finite divisors. -/
def FaltingsZetaVerticalEffective (d : PrimeZ →₀ ℤ) : Prop :=
  0 ≤ d ∧ ∀ c ∈ d.support, (C.f c.1).asIdeal ≠ ⊥

include hregular in
/-- The vertical primes over places of norm `≤ M` form a finite set (A01: finitely many
components per fibre). -/
theorem faltingsZeta_vertical_normLe_finite (M : ℕ) :
    {c : PrimeZ | ∃ hc : (C.f c.1).asIdeal ≠ ⊥,
      Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal ≤ M}.Finite := by
  let Fc : Ideal (𝓞 K) → Set PrimeZ := fun I =>
    {c | ∃ hc : (C.f c.1).asIdeal ≠ ⊥, (faltingsZetaPlace C c hc).asIdeal = I}
  have hFc : ∀ I, (Fc I).Finite := by
    intro I
    by_cases hne : (Fc I).Nonempty
    · obtain ⟨c0, hc0, hI0⟩ := hne
      apply (RR.actualRRFibre_components_finite C hregular (faltingsZetaPlace C c0 hc0)).subset
      rintro c ⟨hc, hI⟩
      show (C.f c.1).asIdeal = (faltingsZetaPlace C c0 hc0).asIdeal
      rw [hI0, ← hI]
      rfl
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  apply ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) M).biUnion (fun I _ => hFc I)).subset
  rintro c ⟨hc, hM⟩
  exact Set.mem_biUnion (x := (faltingsZetaPlace C c hc).asIdeal) hM ⟨hc, rfl⟩

/-- A single term of an effective vertical divisor is bounded by the total weight. -/
theorem faltingsZeta_term_le_height
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (d : PrimeZ →₀ ℤ)
    (hd : 0 ≤ d) (c : PrimeZ) (hc : c ∈ d.support) :
    (d c : ℝ) * (Sz).pair L (finitePrime PrimeZ PlaceZ c) ≤
      faltingsZetaHeight C hregular hdim hSmooth P A hConnected L d := by
  rw [faltingsZetaHeight_eq_sum]
  refine Finset.single_le_sum (f := fun c' => (d c' : ℝ) * (Sz).pair L (finitePrime PrimeZ PlaceZ c'))
    (fun c' _ => mul_nonneg (by exact_mod_cast hd c') (h.pair_prime_nonneg c')) hc

/-- **Local finiteness in the vertical directions.** For every `T`, only finitely many classes
modulo (−2)-curves of effective vertical divisors `V` have `⟨L, V⟩ ≤ T`. -/
theorem faltingsZeta_vertical_locallyFinite
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (T : ℝ) :
    {x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L |
      ∃ d : PrimeZ →₀ ℤ, FaltingsZetaVerticalEffective C d ∧
        (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) = x ∧
        faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x ≤ T}.Finite := by
  set a : PrimeZ → ℝ := fun c => (Sz).pair L (finitePrime PrimeZ PlaceZ c) with ha
  have hB := faltingsZeta_vertical_normLe_finite C hregular ⌊Real.exp T⌋₊
  set Nb : ℕ := ⌊T / Real.log 2⌋₊ with hNb
  let G : Finset (PrimeZ →₀ ℤ) := hB.toFinset.finsupp (fun _ => Finset.Icc 0 (Nb : ℤ))
  apply ((G.finite_toSet).image
    (fun d : PrimeZ →₀ ℤ => (d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L))).subset
  rintro x ⟨d, ⟨hd0, hdv⟩, rfl, hT⟩
  rw [faltingsZetaClassHeight_mk] at hT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the key bound for a positive component of `d`
  have hkey : ∀ c ∈ d.support, 0 < a c →
      (∃ hc : (C.f c.1).asIdeal ≠ ⊥,
        Ideal.absNorm (faltingsZetaPlace C c hc).asIdeal ≤ ⌊Real.exp T⌋₊) ∧ d c ≤ Nb := by
    intro c hc hpos
    have hcv := hdv c hc
    have hterm := faltingsZeta_term_le_height C hregular hdim hSmooth P A hConnected L h d hd0 c hc
    have hdc1 : (1 : ℝ) ≤ d c := by
      have h0 : 0 ≤ d c := hd0 c
      have h1 : d c ≠ 0 := Finsupp.mem_support_iff.mp hc
      have : (1 : ℤ) ≤ d c := by omega
      exact_mod_cast this
    have hlogle := faltingsZeta_log_norm_le_pair C hregular hdim hSmooth P A hConnected L c hcv hpos
    have hlog2le := faltingsZeta_log_two_le_log_norm C c hcv
    have hac : a c ≤ T := by
      calc a c ≤ (d c : ℝ) * a c := le_mul_of_one_le_left hpos.le hdc1
        _ ≤ T := hterm.trans hT
    refine ⟨⟨hcv, ?_⟩, ?_⟩
    · apply Nat.le_floor
      have hNpos : (0 : ℝ) < Ideal.absNorm (faltingsZetaPlace C c hcv).asIdeal := by
        have := faltingsZeta_log_norm_pos C c hcv
        by_contra hle
        push_neg at hle
        have h0 : (Ideal.absNorm (faltingsZetaPlace C c hcv).asIdeal : ℝ) = 0 :=
          le_antisymm hle (Nat.cast_nonneg _)
        rw [h0, Real.log_zero] at this
        exact lt_irrefl _ this
      exact (Real.log_le_iff_le_exp hNpos).mp (hlogle.trans hac)
    · have hle : (d c : ℝ) * Real.log 2 ≤ T :=
        calc (d c : ℝ) * Real.log 2
            ≤ (d c : ℝ) * a c :=
              mul_le_mul_of_nonneg_left (hlog2le.trans hlogle) (by linarith)
          _ ≤ T := hterm.trans hT
      have hdiv : (d c : ℝ) ≤ T / Real.log 2 := (le_div_iff₀ hlog2).mpr hle
      have hnat : (d c).toNat ≤ Nb := by
        apply Nat.le_floor
        rw [show (((d c).toNat : ℕ) : ℝ) = (d c : ℝ) by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (hd0 c)]]
        exact hdiv
      have := Int.toNat_le.mp hnat
      exact this
  refine ⟨d.filter (fun c => 0 < a c), ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_finsupp_iff]
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [Finsupp.support_filter, Finset.mem_filter] at hc
      rw [Set.Finite.mem_toFinset]
      exact (hkey c hc.1 hc.2).1
    · intro c _
      rw [Finsupp.filter_apply, Finset.mem_Icc]
      split_ifs with hpos
      · by_cases hcs : c ∈ d.support
        · exact ⟨hd0 c, (hkey c hcs hpos).2⟩
        · rw [Finsupp.notMem_support_iff.mp hcs]
          exact ⟨le_refl 0, Int.natCast_nonneg _⟩
      · exact ⟨le_refl 0, Int.natCast_nonneg _⟩
  · show ((d.filter (fun c => 0 < a c) : PrimeZ →₀ ℤ) :
        FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) = d
    rw [QuotientAddGroup.eq]
    have hsplit := Finsupp.filter_pos_add_filter_neg d (fun c => 0 < a c)
    have hrest : -d.filter (fun c => 0 < a c) + d = d.filter (fun c => ¬ 0 < a c) := by
      rw [neg_add_eq_sub, sub_eq_iff_eq_add']
      exact hsplit.symm
    rw [hrest, mem_faltingsZetaMinusTwoLattice_iff]
    intro c hc
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hc
    rw [mem_faltingsZetaMinusTwoSet_iff]
    exact ⟨hdv c hc.1, le_antisymm (not_lt.mp hc.2) (h.pair_prime_nonneg c)⟩

/-- **Local finiteness with a fixed flat part.** For a fixed finite divisor `H` and every `T`, only
finitely many classes `[H + V]` with `V ≥ 0` vertical have `⟨L, H + V⟩ ≤ T`. -/
theorem faltingsZeta_locallyFinite_fixedPart
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) (H : PrimeZ →₀ ℤ) (T : ℝ) :
    {x : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L |
      ∃ d : PrimeZ →₀ ℤ, FaltingsZetaVerticalEffective C d ∧
        ((H + d : PrimeZ →₀ ℤ) : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) = x ∧
        faltingsZetaClassHeight C hregular hdim hSmooth P A hConnected L x ≤ T}.Finite := by
  apply ((faltingsZeta_vertical_locallyFinite C hregular hdim hSmooth P A hConnected L h
    (T - faltingsZetaHeight C hregular hdim hSmooth P A hConnected L H)).image
    (fun y => (H : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L) + y)).subset
  rintro x ⟨d, hd, rfl, hT⟩
  refine ⟨(d : FaltingsZetaClass C hregular hdim hSmooth P A hConnected L), ⟨d, hd, rfl, ?_⟩, ?_⟩
  · rw [faltingsZetaClassHeight_mk, map_add] at hT
    rw [faltingsZetaClassHeight_mk]
    linarith
  · rw [QuotientAddGroup.mk_add]

end Integral

end ArithCoh.Faltings.Zeta
