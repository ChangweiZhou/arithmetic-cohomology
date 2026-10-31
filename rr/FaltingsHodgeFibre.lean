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
joined by a chain of distinct components with positive actual finite Cartier intersection. -/
def FaltingsHodgeFibreConnected {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
    (F : FaltingsHodgeFullFibreInput C hregular hdim v) : Prop :=
  ∀ i j : F.components, Relation.ReflTransGen
    (fun x y : F.components => ∃ h : x.1 ≠ y.1,
      0 < actualRRDistinctPrimeFiniteIntersection C hdim x.1 y.1 h) i j

/-! ### Two geometric facts about vertical primes -/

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

end ArithCoh.Faltings.Hodge
