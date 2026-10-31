import FaltingsIfacePairing
import FaltingsRRVerticalRestrictionIntersection
import FaltingsRRVerticalNativeDegreeWord
import FaltingsRRPublicNamesUnfold
import RequestProject.Faltings.Calculus.WeightedFibreHodge

/-! # Faltings 1984, §5: the fibre algebra of Theorem 4(a), 4(b) (roadmap M15, lane H)

Rows H01–H04 of FRR_ROADMAP_NOETHER.md, on the actual surface `C.X` and the actual
pairing of the d1 interface `ArakelovPairingSpec` (every instance equals
`actualRRIntersection`, `ArakelovPairingSpec.pair_eq_actual`).

* **H01** (p. 407): `faltingsHodge_fibreShift_square`, (D + tF_w)² = D² + 2tε_w deg D_K, and
  `faltingsHodge_exists_positive_square`: a positive-square direction exists when deg D_K > 0.
* **H02** (Theorem 4(a), pp. 408–409): `faltingsHodge_fibre_negSemidef` (real coefficients) and
  `faltingsHodge_fibre_pair_nonpos` (integral divisors Σ z_i C_i): the pairing is negative
  semidefinite on V_v. The matrix facts are produced from the actual pairing:
  symmetry, a_i > 0, off-diagonal ≥ 0 (actual Cartier lengths, vertical Green terms are 0),
  and (C_i, F_v) = 0 (from the actual native restriction degree).
* **H03** (Theorem 4(a)): `faltingsHodge_fibre_square_zero_iff`: square zero iff u = c·a.
  For v ∈ S_∞, V_v = ℝ·F_w is isotropic: `faltingsHodge_infiniteFibre_square`.
* **H04** (Theorem 4(b)): `faltingsHodge_pair_vertical_distinct_places`,
  `faltingsHodge_pair_vertical_infiniteFibre` (orthogonality), and
  `faltingsHodge_vertical_negSemidef`, `faltingsHodge_vertical_pair_nonpos` (the sum).

## Hypotheses (rule (f)7)

1. `FaltingsHodgeFullFibreInput C hregular hdim v` is a **typed hypothesis standing for
   roadmap row A01** (full fibre divisors, M12, lane F, not built yet). It records the
   components of F_v (exactly the vertical primes over v), their multiplicities a_C > 0, and
   `restrictionDegree_zero`: the actual native restriction degree of O(F_v) to each component
   is 0. For F_v = div(ϖ_v) near F_v this is the triviality of O(F_v) on the fibre; deriving
   it from the A01 construction is M12's obligation. The field does not mention the pairing.
2. `FaltingsHodgeFibreConnected` is a **typed hypothesis for connectedness of F_v** (Deligne
   session, "connected fibres"): any two components are joined by a chain of components with
   positive actual finite Cartier intersection. Only H03 uses it.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Arithmetic
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Hodge

/-! ### Generic bilinear expansion (no geometry) -/

/-- Biadditivity on finite integral combinations. -/
theorem faltingsHodge_pair_sum_sum {Dv : Type*} [AddCommGroup Dv]
    (I : AdditiveIntersection Dv) {ι : Type*} [Fintype ι] (e : ι → Dv) (z : ι → ℤ) :
    I.pair (∑ i, z i • e i) (∑ j, z j • e j) =
      ∑ i, ∑ j, (z i : ℝ) * I.pair (e i) (e j) * (z j : ℝ) := by
  let R : Dv → Dv →+ ℝ := fun a => AddMonoidHom.mk' (I.pair a) (I.add_right a)
  let L : Dv → Dv →+ ℝ := fun b => AddMonoidHom.mk' (fun a => I.pair a b)
    (fun a a' => I.add_left a a' b)
  have hL : I.pair (∑ i, z i • e i) (∑ j, z j • e j) =
      L (∑ j, z j • e j) (∑ i, z i • e i) := rfl
  rw [hL, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul]
  change (z i : ℝ) * R (e i) (∑ j, z j • e j) = _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul, zsmul_eq_mul]
  change (z i : ℝ) * ((z j : ℝ) * I.pair (e i) (e j)) = _
  ring

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local instance faltingsHodgeFibreTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

/-! ### The A01 hypothesis and the Del connectedness hypothesis -/

/-- The divisor Σ_{c ∈ s} a_c · c (no archimedean part). -/
def faltingsHodgeFibreDivisor (s : Finset (RR.Prime C)) (a : RR.Prime C → ℕ) : RR.Divisor C :=
  (∑ c ∈ s, Finsupp.single c (a c : ℤ), 0)

/-- **Typed hypothesis for roadmap row A01** (M12, not built yet): the full fibre
F_v = Σ_C a_C · C of the finite place v. `components` are exactly the vertical primes over v,
the multiplicities are positive, and O(F_v) restricted to each component has actual native
degree 0 (O(F_v) is trivial along F_v since F_v = div(ϖ_v) there). -/
structure FaltingsHodgeFullFibreInput (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) where
  components : Finset (RR.Prime C)
  mem_components : ∀ c : RR.Prime C, c ∈ components ↔ (C.f c.1).asIdeal = v.asIdeal
  multiplicity : RR.Prime C → ℕ
  multiplicity_pos : ∀ c ∈ components, 0 < multiplicity c
  restrictionDegree_zero : ∀ (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥), c ∈ components →
    actualRRNativeRestrictionDegree C c hc
      (RR.divisorSheaf C hregular hdim (faltingsHodgeFibreDivisor C components multiplicity))
      (RR.divisorSheaf_locallyRankOne C hregular hdim
        (faltingsHodgeFibreDivisor C components multiplicity)) = 0

variable {C hregular hdim}

namespace FaltingsHodgeFullFibreInput
variable {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
  (F : FaltingsHodgeFullFibreInput C hregular hdim v)

/-- The full fibre divisor F_v. -/
abbrev fibre : RR.Divisor C := faltingsHodgeFibreDivisor C F.components F.multiplicity

theorem vertical (i : F.components) : (C.f i.1.1).asIdeal ≠ ⊥ := by
  rw [(F.mem_components i.1).mp i.2]
  exact v.ne_bot

/-- The real multiplicity vector a. -/
def mult (i : F.components) : ℝ := (F.multiplicity i.1 : ℝ)

theorem mult_pos (i : F.components) : 0 < F.mult i := by
  unfold mult
  exact_mod_cast F.multiplicity_pos i.1 i.2

end FaltingsHodgeFullFibreInput

/-- **Typed hypothesis for connectedness of F_v** (Deligne session): any two components are
joined by a chain of distinct components with positive actual finite Cartier intersection.

This is a conclusion shape, not a claim: it is false without geometric irreducibility of the
generic fibre (a curve over 𝓞_L viewed over 𝓞_K, L ⊋ K, has disconnected split fibres). The
expected discharge is `GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve) →
FaltingsHodgeFibreConnected F`; consumers such as `FaltingsModuliSurface` carry `geomIrred`. -/
def FaltingsHodgeFibreConnected {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput C hregular hdim v) : Prop :=
  ∀ i j : F.components, Relation.ReflTransGen
    (fun x y : F.components => ∃ h : x.1 ≠ y.1,
      0 < actualRRDistinctPrimeFiniteIntersection C hdim x.1 y.1 h) i j

/-! ### Two geometric facts about vertical primes -/

omit [IsIntegral C.X] in
/-- A point in the closure of a vertical prime lies over the same place. -/
theorem faltingsHodge_place_of_mem_closure (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥)
    (x : C.X) (hx : x ∈ closure ({c.1} : Set C.X)) :
    (C.f x).asIdeal = (C.f c.1).asIdeal := by
  have hcl : C.f x ∈ closure ({C.f c.1} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    map_mem_closure C.f.continuous hx (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; rfl)
  have hle : (C.f c.1).asIdeal ≤ (C.f x).asIdeal :=
    (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr ((PrimeSpectrum.le_iff_mem_closure _ _).mpr hcl)
  have hmax : (C.f c.1).asIdeal.IsMaximal :=
    (IsDedekindDomain.HeightOneSpectrum.isMaximal ⟨(C.f c.1).asIdeal, (C.f c.1).isPrime, hc⟩)
  exact (hmax.eq_of_le (C.f x).isPrime.ne_top hle).symm

/-- Off the diagonal the actual Green term of a vertical prime is zero. -/
theorem faltingsHodge_greenIntersection_vertical
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (p q : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥) (w : InfinitePlace K) :
    actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w = 0 := by
  unfold actualRRPrimeGreenIntersection
  rw [dif_neg hp]

omit [IsIntegral C.X] in
theorem faltingsHodge_finiteIntersection_nonneg (p q : RR.Prime C) (hpq : p ≠ q) :
    0 ≤ actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  unfold actualRRDistinctPrimeFiniteIntersection
  exact Finset.sum_nonneg fun x _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

/-! ### The actual pairing on vertical primes -/

section Pairing
variable {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding)}
  (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)

/-- (C_p, C_q) for a vertical p ≠ q is the actual finite Cartier intersection. -/
theorem faltingsHodge_pair_vertical_ne (p q : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥)
    (hpq : p ≠ q) :
    S.pair (finitePrime (RR.Prime C) (InfinitePlace K) p)
        (finitePrime (RR.Prime C) (InfinitePlace K) q) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq := by
  rw [S.horiz_kernel p q hpq, Finset.sum_eq_zero (fun w _ => by
    rw [faltingsHodge_greenIntersection_vertical hSmooth P A hConnected p q hp w, mul_zero]),
    add_zero]

/-- (C_p, C_q) for a vertical p is deg(O(q)|_p) · log N(v_p). -/
theorem faltingsHodge_pair_vertical_eq_degree (p q : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥) :
    S.pair (finitePrime (RR.Prime C) (InfinitePlace K) p)
        (finitePrime (RR.Prime C) (InfinitePlace K) q) =
      (actualRRNativePrimeRestrictionDegree C p hp hregular hdim q : ℝ) *
        Real.log (Ideal.absNorm (C.f p.1).asIdeal : ℝ) := by
  rw [S.pair_prime]
  exact (actualRRVerticalPrimeRestrictionDegree_intersection C hregular hdim hSmooth P A
    hConnected p hp q).symm

/-- **H04, finite part.** Components over distinct finite places are orthogonal. -/
theorem faltingsHodge_pair_vertical_distinct_places (p q : RR.Prime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) (hq : (C.f q.1).asIdeal ≠ ⊥)
    (hpq : (C.f p.1).asIdeal ≠ (C.f q.1).asIdeal) :
    S.pair (finitePrime (RR.Prime C) (InfinitePlace K) p)
        (finitePrime (RR.Prime C) (InfinitePlace K) q) = 0 := by
  have hne : p ≠ q := fun h => hpq (by rw [h])
  rw [faltingsHodge_pair_vertical_ne S p q hp hne]
  apply RR.distinctPrimeFiniteIntersection_eq_zero_of_disjoint C hdim p q hne
  rw [Set.disjoint_left]
  intro x hx1 hx2
  exact hpq ((faltingsHodge_place_of_mem_closure p hp x hx1).symm.trans
    (faltingsHodge_place_of_mem_closure q hq x hx2))

/-- A vertical prime has generic degree 0, so it pairs to 0 with every real combination
of archimedean fibres. -/
theorem faltingsHodge_pair_vertical_includeInfinite (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) (r : InfinitePlace K → ℝ) :
    S.pair (finitePrime (RR.Prime C) (InfinitePlace K) p)
        (includeInfinite (RR.Prime C) (InfinitePlace K) r) = 0 := by
  rw [S.pair_includeInfinite]
  have h0 := RR.primeGenericDegree_vertical C hregular hdim p hp
  dsimp only [RR.primeGenericDegree] at h0
  change finiteGenericDegree _ (Finsupp.single p (1 : ℤ)) * archFibreMass r = 0
  unfold finiteGenericDegree
  rw [Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul]), h0]
  simp only [mul_zero, zero_mul]

/-- **H04, mixed part.** A vertical prime is orthogonal to every t · F_w. -/
theorem faltingsHodge_pair_vertical_infiniteFibre (p : RR.Prime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) (w : InfinitePlace K) (t : ℝ) :
    S.pair (finitePrime (RR.Prime C) (InfinitePlace K) p)
        (infiniteFibre (RR.Prime C) (InfinitePlace K) w t) = 0 :=
  faltingsHodge_pair_vertical_includeInfinite S p hp _

/-- **Theorem 4(a) for v ∈ S_∞.** V_w = ℝ · F_w is isotropic: every element has square 0
(so the form is negative semidefinite on V_w and its square-zero elements are the multiples
of F_w). -/
theorem faltingsHodge_infiniteFibre_square (w : InfinitePlace K) (s t : ℝ) :
    S.pair (infiniteFibre (RR.Prime C) (InfinitePlace K) w s)
      (infiniteFibre (RR.Prime C) (InfinitePlace K) w t) = 0 :=
  S.fibre_fibre w w s t

/-! ### H01: the positive-square direction -/

/-- **H01.** (D + tF_w)² = D² + 2tε_w deg D_K. -/
theorem faltingsHodge_fibreShift_square (D : RR.Divisor C) (w : InfinitePlace K) (t : ℝ) :
    S.pair (D + infiniteFibre (RR.Prime C) (InfinitePlace K) w t)
        (D + infiniteFibre (RR.Prime C) (InfinitePlace K) w t) =
      S.pair D D + 2 * t * (w.mult : ℝ) *
        finiteGenericDegree (RR.primeGenericDegree C hregular hdim) D.1 := by
  rw [S.toAdditiveIntersection.add_left, S.add_right, S.add_right, S.fibre_fibre,
    S.symm (infiniteFibre (RR.Prime C) (InfinitePlace K) w t) D, S.fibre_right]
  ring

/-- **H01.** If deg D_K > 0 then D + tF_w has positive square for all t ≫ 0. -/
theorem faltingsHodge_exists_positive_square (D : RR.Divisor C) (w : InfinitePlace K)
    (hdeg : 0 < finiteGenericDegree (RR.primeGenericDegree C hregular hdim) D.1) :
    ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t →
      0 < S.pair (D + infiniteFibre (RR.Prime C) (InfinitePlace K) w t)
        (D + infiniteFibre (RR.Prime C) (InfinitePlace K) w t) := by
  have hm : (0 : ℝ) < (w.mult : ℝ) := by exact_mod_cast InfinitePlace.mult_pos
  have hpos : 0 < 2 * (w.mult : ℝ) *
      finiteGenericDegree (RR.primeGenericDegree C hregular hdim) D.1 := by positivity
  refine ⟨(|S.pair D D| + 1) / (2 * (w.mult : ℝ) *
      finiteGenericDegree (RR.primeGenericDegree C hregular hdim) D.1), fun t ht => ?_⟩
  rw [faltingsHodge_fibreShift_square S D w t]
  have h1 := (div_le_iff₀ hpos).mp ht
  have h2 := neg_abs_le (S.pair D D)
  nlinarith

/-! ### H02, H03: Theorem 4(a) at a finite place -/

variable {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}

/-- The actual component intersection matrix (C_i, C_j) of F_v. -/
def faltingsHodgeFibreMatrix (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (i j : F.components) : ℝ :=
  S.pair (finitePrime (RR.Prime C) (InfinitePlace K) i.1)
    (finitePrime (RR.Prime C) (InfinitePlace K) j.1)

theorem faltingsHodge_fibreMatrix_symm (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (i j : F.components) :
    faltingsHodgeFibreMatrix S F i j = faltingsHodgeFibreMatrix S F j i :=
  S.symm _ _

theorem faltingsHodge_fibreMatrix_off_nonneg
    (F : FaltingsHodgeFullFibreInput C hregular hdim v) (i j : F.components) (hij : i ≠ j) :
    0 ≤ faltingsHodgeFibreMatrix S F i j := by
  have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  unfold faltingsHodgeFibreMatrix
  rw [faltingsHodge_pair_vertical_ne S i.1 j.1 (F.vertical i) hne]
  exact faltingsHodge_finiteIntersection_nonneg i.1 j.1 hne

/-- (C_i, F_v) = 0, from the A01 field `restrictionDegree_zero` and the actual native
restriction degree of the literal word of O(F_v). -/
theorem faltingsHodge_fibreMatrix_row_zero
    (F : FaltingsHodgeFullFibreInput C hregular hdim v) (i : F.components) :
    ∑ j : F.components, faltingsHodgeFibreMatrix S F i j * F.mult j = 0 := by
  have hv := F.vertical i
  set n : RR.Prime C → ℤ := fun q => actualRRNativePrimeRestrictionDegree C i.1 hv hregular hdim q
    with hn
  have hw : ((F.fibre).1.support.toList.map (fun q => (F.fibre).1 q * n q)).sum = 0 := by
    rw [hn, ← actualRRNativeFiniteWordRestrictionDegree C i.1 hv hregular hdim]
    exact F.restrictionDegree_zero i.1 hv i.2
  rw [Finset.sum_map_toList] at hw
  have hkey : ∑ x ∈ (F.fibre).1.support, (F.fibre).1 x * n x =
      ∑ c ∈ F.components, (F.multiplicity c : ℤ) * n c := by
    calc ∑ x ∈ (F.fibre).1.support, (F.fibre).1 x * n x
        = (F.fibre).1.sum (fun q z => z * n q) := rfl
      _ = (∑ c ∈ F.components, Finsupp.single c (F.multiplicity c : ℤ)).sum
            (fun q z => z * n q) := rfl
      _ = ∑ c ∈ F.components, (Finsupp.single c (F.multiplicity c : ℤ)).sum
            (fun q z => z * n q) :=
          (Finsupp.sum_finset_sum_index (fun q => zero_mul _) (fun q a b => add_mul a b _)).symm
      _ = _ := Finset.sum_congr rfl (fun c _ => Finsupp.sum_single_index (zero_mul _))
  rw [hkey] at hw
  have hrow : ∀ j : F.components, faltingsHodgeFibreMatrix S F i j * F.mult j =
      Real.log (Ideal.absNorm (C.f i.1.1).asIdeal : ℝ) *
        (((F.multiplicity j.1 : ℤ) * n j.1 : ℤ) : ℝ) := by
    intro j
    unfold faltingsHodgeFibreMatrix FaltingsHodgeFullFibreInput.mult
    rw [faltingsHodge_pair_vertical_eq_degree S i.1 j.1 hv]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun j _ => hrow j), ← Finset.mul_sum, ← Int.cast_sum,
    Finset.sum_coe_sort F.components (fun c => (F.multiplicity c : ℤ) * n c), hw,
    Int.cast_zero, mul_zero]

/-- **H02 (Theorem 4(a)), real form.** The actual pairing is negative semidefinite on the
real span V_v of the components of F_v. Hypothesis: A01 (`F`). -/
theorem faltingsHodge_fibre_negSemidef (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (u : F.components → ℝ) :
    componentIntersection (faltingsHodgeFibreMatrix S F) u u ≤ 0 :=
  fibreIntersection_nonpos (faltingsHodgeFibreMatrix S F) F.mult u F.mult_pos
    (faltingsHodge_fibreMatrix_symm S F) (faltingsHodge_fibreMatrix_row_zero S F)
    (faltingsHodge_fibreMatrix_off_nonneg S F)

/-- The real form agrees with the pairing on integral divisors Σ z_i C_i. -/
theorem faltingsHodge_fibre_pair_eq (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (z : F.components → ℤ) :
    S.pair (∑ i, z i • finitePrime (RR.Prime C) (InfinitePlace K) i.1)
        (∑ i, z i • finitePrime (RR.Prime C) (InfinitePlace K) i.1) =
      componentIntersection (faltingsHodgeFibreMatrix S F) (fun i => (z i : ℝ))
        (fun i => (z i : ℝ)) :=
  faltingsHodge_pair_sum_sum S.toAdditiveIntersection _ z

/-- **H02 (Theorem 4(a)), integral form.** (D, D) ≤ 0 for D = Σ z_i C_i supported on F_v. -/
theorem faltingsHodge_fibre_pair_nonpos (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (z : F.components → ℤ) :
    S.pair (∑ i, z i • finitePrime (RR.Prime C) (InfinitePlace K) i.1)
        (∑ i, z i • finitePrime (RR.Prime C) (InfinitePlace K) i.1) ≤ 0 := by
  rw [faltingsHodge_fibre_pair_eq S F z]
  exact faltingsHodge_fibre_negSemidef S F _

/-- Connectedness of F_v gives connectedness of the positive part of the actual matrix. -/
theorem faltingsHodge_fibreMatrix_reachable (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (hconn : FaltingsHodgeFibreConnected F) (i j : F.components) :
    MatrixReachable (faltingsHodgeFibreMatrix S F) i j := by
  induction hconn i j with
  | refl => exact MatrixReachable.refl _
  | tail _ hbc ih =>
      obtain ⟨hne, hpos⟩ := hbc
      refine MatrixReachable.trans ih (MatrixReachable.edge ?_)
      unfold faltingsHodgeFibreMatrix
      rw [faltingsHodge_pair_vertical_ne S _ _ (F.vertical _) hne]
      exact hpos

/-- **H03 (Theorem 4(a)), radical.** On V_v the square vanishes exactly on the real multiples
of F_v = Σ a_i C_i. Hypotheses: A01 (`F`), connectedness of F_v (`hconn`). -/
theorem faltingsHodge_fibre_square_zero_iff (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (hconn : FaltingsHodgeFibreConnected F) (u : F.components → ℝ) :
    componentIntersection (faltingsHodgeFibreMatrix S F) u u = 0 ↔
      ∃ c : ℝ, ∀ i, u i = c * F.mult i := by
  by_cases hne : Nonempty F.components
  · exact fibreIntersection_zero_iff_multiple_of_full_fibre (faltingsHodgeFibreMatrix S F)
      F.mult u F.mult_pos (faltingsHodge_fibreMatrix_symm S F)
      (faltingsHodge_fibreMatrix_row_zero S F) (faltingsHodge_fibreMatrix_off_nonneg S F)
      (faltingsHodge_fibreMatrix_reachable S F hconn) hne.some
  · have hE : IsEmpty F.components := not_nonempty_iff.mp hne
    constructor
    · intro _
      exact ⟨0, fun i => (hE.false i).elim⟩
    · intro _
      simp only [componentIntersection, Finset.univ_eq_empty, Finset.sum_empty]

/-- **H03, integral form.** (D, D) = 0 for D = Σ z_i C_i iff z = c · a for a real c. -/
theorem faltingsHodge_fibre_pair_zero_iff (F : FaltingsHodgeFullFibreInput C hregular hdim v)
    (hconn : FaltingsHodgeFibreConnected F) (z : F.components → ℤ) :
    S.pair (∑ i, z i • finitePrime (RR.Prime C) (InfinitePlace K) i.1)
        (∑ i, z i • finitePrime (RR.Prime C) (InfinitePlace K) i.1) = 0 ↔
      ∃ c : ℝ, ∀ i, (z i : ℝ) = c * F.mult i := by
  rw [faltingsHodge_fibre_pair_eq S F z]
  exact faltingsHodge_fibre_square_zero_iff S F hconn _

end Pairing
end ArithCoh.Faltings.Hodge
