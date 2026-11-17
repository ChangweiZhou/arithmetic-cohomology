import FaltingsRRFibreDivisorHodge
import RequestProject.Zhang.FibreTwist

/-!
# Zhang (1992), Lemma 4.3 on the actual fibres of the arithmetic surface

`FibreTwist.lean` proves the numerical content of Lemma 4.3 for an abstract
integral intersection matrix `M` of a connected fibre (`FibreMatrix M`) and
component degrees `d`. Here the matrix and the degrees are the actual ones of
the Deligne branch:

* `M i j = deg (O(C_j)|_{C_i})`, the native restriction degree
  `actualRRNativePrimeRestrictionDegree` of the prime divisor `C_j` on the
  component `C_i` of the fibre `F_v` (`FaltingsHodgeFullFibreInput`);
* `d i = deg (O(D)|_{C_i})`, the native restriction degree of `O(D)`.

We prove that `M` satisfies `FibreMatrix` — symmetry, nonnegative
off-diagonal entries, connectivity — from the branch's pairing: on vertical
primes `(C_i, C_j) = M i j · log N(v)` (`faltingsHodge_pair_vertical_eq_degree`)
with `log N(v) > 0`, `(C_i, C_j)` is the finite Cartier intersection
`≥ 0` for `i ≠ j`, and the connectivity hypothesis
`FaltingsHodgeFibreConnected F` of the branch. We also prove that the degree
of `O(nD + Σ_j W_j C_j)` on `C_i` is `twistDegree M d n W i`
(`nativeDegree_twist`). Hence **`zhang_lemma_4_3_actual`**: if `O(D)` has
nonnegative degree on every component of a connected fibre and positive
degree on one, then some `O(n₀ D + V₀)`, `n₀ > 0`, `V₀ ≥ 0` supported on the
fibre, has positive native degree on every component of that fibre.

The auxiliary data `hSmooth P A hConnected` are only used to identify the
integer matrix with the pairing (any choice works; the degrees do not depend
on them).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings
  ArithCoh.Faltings.Calculus ArithCoh.Faltings.Arithmetic ArithCoh.Faltings.RiemannRochConstruction
  ArithCoh.Faltings.Hodge

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)}
  (F : FaltingsHodgeFullFibreInput C hregular hdim v)

/-- The integral component intersection matrix `M i j = deg (O(C_j)|_{C_i})`
of the fibre `F_v`. -/
def fibreDegreeMatrix (i j : F.components) : ℤ :=
  actualRRNativePrimeRestrictionDegree C i.1 (F.vertical i) hregular hdim j.1

/-- The degrees `d i = deg (O(D)|_{C_i})` of a divisor on the components. -/
def fibreDivisorDegree (D : RR.Divisor C) (i : F.components) : ℤ :=
  actualRRNativeRestrictionDegree C i.1 (F.vertical i) (RR.divisorSheaf C hregular hdim D)
    (RR.divisorSheaf_locallyRankOne C hregular hdim D)

/-- The degree on `C_i` is linear in the divisor: `Σ_q D_q · deg (O(q)|_{C_i})`. -/
theorem fibreDivisorDegree_eq (D : RR.Divisor C) (i : F.components) :
    fibreDivisorDegree C hregular hdim F D i =
      D.1.sum (fun q a => a * actualRRNativePrimeRestrictionDegree C i.1 (F.vertical i)
        hregular hdim q) :=
  RR.actualRRNativeRestrictionDegree_divisorSheaf C hregular hdim i.1 (F.vertical i) D

theorem fibreDivisorDegree_add (D E : RR.Divisor C) (i : F.components) :
    fibreDivisorDegree C hregular hdim F (D + E) i =
      fibreDivisorDegree C hregular hdim F D i + fibreDivisorDegree C hregular hdim F E i := by
  rw [fibreDivisorDegree_eq, fibreDivisorDegree_eq, fibreDivisorDegree_eq, Prod.fst_add]
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ a b => add_mul a b _)

theorem fibreDivisorDegree_zero (i : F.components) :
    fibreDivisorDegree C hregular hdim F 0 i = 0 := by
  rw [fibreDivisorDegree_eq]
  simp

/-- The degree as an additive map in the divisor. -/
def fibreDivisorDegreeHom (i : F.components) : RR.Divisor C →+ ℤ where
  toFun D := fibreDivisorDegree C hregular hdim F D i
  map_zero' := fibreDivisorDegree_zero C hregular hdim F i
  map_add' D E := fibreDivisorDegree_add C hregular hdim F D E i

theorem fibreDivisorDegree_prime (i j : F.components) :
    fibreDivisorDegree C hregular hdim F (finitePrime (RR.Prime C) (InfinitePlace K) j.1) i =
      fibreDegreeMatrix C hregular hdim F i j := by
  rw [fibreDivisorDegree_eq]
  simp [finitePrime, includeFinite, fibreDegreeMatrix]

/-- **The degree of `O(nD + Σ_j W_j C_j)` on `C_i` is `twistDegree M d n W i`.** -/
theorem nativeDegree_twist (D : RR.Divisor C) (n : ℕ) (W : F.components → ℕ)
    (i : F.components) :
    fibreDivisorDegree C hregular hdim F
        (n • D + ∑ j, W j • finitePrime (RR.Prime C) (InfinitePlace K) j.1) i =
      twistDegree (fibreDegreeMatrix C hregular hdim F) (fibreDivisorDegree C hregular hdim F D)
        n W i := by
  have h := (fibreDivisorDegreeHom C hregular hdim F i).map_add (n • D)
    (∑ j, W j • finitePrime (RR.Prime C) (InfinitePlace K) j.1)
  change fibreDivisorDegreeHom C hregular hdim F i _ = _
  rw [h, map_nsmul, map_sum]
  unfold twistDegree
  simp only [map_nsmul, nsmul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change (W j : ℤ) * fibreDivisorDegree C hregular hdim F _ i = _
  rw [fibreDivisorDegree_prime]
  ring

theorem log_absNorm_pos (i : F.components) :
    0 < Real.log (Ideal.absNorm (C.f i.1.1).asIdeal : ℝ) := by
  rw [(F.mem_components i.1).mp i.2]
  apply Real.log_pos
  exact_mod_cast RingOfIntegers.HeightOneSpectrum.one_lt_absNorm v

local instance zhangFibreTwistTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

section Pairing

variable {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding)}
  (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)

include S in
/-- The pairing of two components is the integer degree times `log N(v)`. -/
theorem fibreDegreeMatrix_pair (i j : F.components) :
    faltingsHodgeFibreMatrix S F i j =
      (fibreDegreeMatrix C hregular hdim F i j : ℝ) *
        Real.log (Ideal.absNorm (C.f i.1.1).asIdeal : ℝ) :=
  faltingsHodge_pair_vertical_eq_degree S i.1 j.1 (F.vertical i)

theorem log_absNorm_eq (i j : F.components) :
    Real.log (Ideal.absNorm (C.f i.1.1).asIdeal : ℝ) =
      Real.log (Ideal.absNorm (C.f j.1.1).asIdeal : ℝ) := by
  rw [(F.mem_components i.1).mp i.2, (F.mem_components j.1).mp j.2]

include S in
/-- **The actual fibre matrix is a `FibreMatrix`** (symmetric, nonnegative
off the diagonal, connected), given the branch's connectivity hypothesis. -/
theorem fibreDegreeMatrix_isFibreMatrix (hconn : FaltingsHodgeFibreConnected F) :
    FibreMatrix (fibreDegreeMatrix C hregular hdim F) := by
  have hpair := fibreDegreeMatrix_pair C hregular hdim F S
  have hlog := log_absNorm_pos C hregular hdim F
  refine ⟨fun i j => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · have h := faltingsHodge_fibreMatrix_symm S F i j
    rw [hpair, hpair, log_absNorm_eq C hregular hdim F j i] at h
    exact_mod_cast mul_right_cancel₀ (hlog i).ne' h
  · have h := faltingsHodge_fibreMatrix_off_nonneg S F i j hij
    rw [hpair] at h
    exact_mod_cast nonneg_of_mul_nonneg_left h (hlog i)
  · have hr := faltingsHodge_fibreMatrix_reachable S F hconn i j
    -- positive entries of the real matrix are positive entries of `M`
    have mono : ∀ a b, MatrixReachable (faltingsHodgeFibreMatrix S F) a b →
        MatrixReachable (realMatrix (fibreDegreeMatrix C hregular hdim F)) a b := by
      intro a b h
      induction h with
      | refl x => exact MatrixReachable.refl x
      | @edge x y hxy =>
          refine MatrixReachable.edge ?_
          rw [hpair] at hxy
          unfold realMatrix
          exact pos_of_mul_pos_left hxy (hlog x).le
      | symm _ ih => exact MatrixReachable.symm ih
      | trans _ _ ih1 ih2 => exact MatrixReachable.trans ih1 ih2
    exact mono i j hr

include S in
/-- **Zhang, Lemma 4.3, on an actual fibre.** Let `F_v` be a connected
fibre of the arithmetic surface. If `O(D)` has nonnegative native degree on
every component of `F_v` and positive degree on some component (positivity of
`L_ℚ`), then there are `n₀ > 0` and multiplicities `W ≥ 0` such that
`O(n₀ D + Σ_j W_j C_j)` has positive native degree on every component of
`F_v`. -/
theorem zhang_lemma_4_3_actual (hconn : FaltingsHodgeFibreConnected F) (D : RR.Divisor C)
    (hnn : ∀ i, 0 ≤ fibreDivisorDegree C hregular hdim F D i)
    (hpos : ∃ i, 0 < fibreDivisorDegree C hregular hdim F D i) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ W : F.components → ℕ, ∀ i,
      0 < fibreDivisorDegree C hregular hdim F
        (n₀ • D + ∑ j, W j • finitePrime (RR.Prime C) (InfinitePlace K) j.1) i := by
  obtain ⟨n₀, W, hn₀, hW⟩ := exists_positive_twist
    (fibreDegreeMatrix_isFibreMatrix C hregular hdim F S hconn) _ hnn hpos
  exact ⟨n₀, hn₀, W, fun i => by rw [nativeDegree_twist]; exact hW i⟩

end Pairing

end ArithCoh.Zhang
