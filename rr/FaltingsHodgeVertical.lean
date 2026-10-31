import FaltingsHodgeFibre

/-! # Faltings 1984, Theorem 4(b): the vertical sum (roadmap M15, row H04, lane H)

V = ⊕_{v ∈ S} V_v. For a finite set `T` of finite places, the index of all components of
the fibres F_v (v ∈ T) is `Σ v : T, (F v).components`. The actual pairing matrix on it is
block diagonal (components over distinct places do not meet:
`faltingsHodge_pair_vertical_distinct_places`), so its quadratic form is the sum of the
fibre forms and is ≤ 0 (`faltingsHodge_vertical_negSemidef`). Archimedean fibres are
orthogonal to vertical components and isotropic, so adding any real Σ r_w F_w does not change
the square (`faltingsHodge_vertical_pair_eq`, `faltingsHodge_vertical_pair_nonpos`).

Hypothesis (rule (f)7): `F`, the A01 full-fibre data at every finite place
(`FaltingsHodgeFullFibreInput`, a typed hypothesis until M12 builds A01). Connectedness is
not used here.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.Arithmetic
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Hodge

/-- Additivity in the left argument on finite integral combinations. -/
theorem faltingsHodge_pair_sum_left {Dv : Type*} [AddCommGroup Dv]
    (I : AdditiveIntersection Dv) {ι : Type*} [Fintype ι] (e : ι → Dv) (z : ι → ℤ) (b : Dv) :
    I.pair (∑ i, z i • e i) b = ∑ i, (z i : ℝ) * I.pair (e i) b := by
  let L : Dv →+ ℝ := AddMonoidHom.mk' (fun a => I.pair a b) (fun a a' => I.add_left a a' b)
  change L (∑ i, z i • e i) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, zsmul_eq_mul]
  rfl

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} [IsIntegral C.X]
  {hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y)}
  {hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2}
local instance faltingsHodgeVerticalTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
  {P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf)}
  {hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding)}
  (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
  (T : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
  (F : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), FaltingsHodgeFullFibreInput C hregular hdim v)

/-- All components of the fibres over the places in `T`. -/
abbrev FaltingsHodgeVerticalIndex : Type :=
  Σ v : T, (F v.1).components

/-- The actual pairing matrix on the components of ⊕_{v ∈ T} V_v. -/
def faltingsHodgeVerticalMatrix (x y : FaltingsHodgeVerticalIndex T F) : ℝ :=
  S.pair (finitePrime (RR.Prime C) (InfinitePlace K) x.2.1)
    (finitePrime (RR.Prime C) (InfinitePlace K) y.2.1)

/-- **H04.** The matrix is block diagonal: V_v ⟂ V_{v'} for v ≠ v'. -/
theorem faltingsHodge_verticalMatrix_block (x y : FaltingsHodgeVerticalIndex T F)
    (hxy : x.1 ≠ y.1) : faltingsHodgeVerticalMatrix S T F x y = 0 := by
  apply faltingsHodge_pair_vertical_distinct_places S _ _ ((F x.1.1).vertical x.2)
    ((F y.1.1).vertical y.2)
  rw [((F x.1.1).mem_components _).mp x.2.2, ((F y.1.1).mem_components _).mp y.2.2]
  intro h
  exact hxy (Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h))

/-- The quadratic form on ⊕_{v ∈ T} V_v is the sum of the fibre forms. -/
theorem faltingsHodge_vertical_eq_sum (u : FaltingsHodgeVerticalIndex T F → ℝ) :
    componentIntersection (faltingsHodgeVerticalMatrix S T F) u u =
      ∑ v : T, componentIntersection (faltingsHodgeFibreMatrix S (F v.1))
        (fun i => u ⟨v, i⟩) (fun i => u ⟨v, i⟩) := by
  unfold componentIntersection
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma, Finset.sum_eq_single v]
  · rfl
  · intro v' _ hv'
    apply Finset.sum_eq_zero
    intro j _
    rw [faltingsHodge_verticalMatrix_block S T F ⟨v, i⟩ ⟨v', j⟩ (Ne.symm hv'), mul_zero,
      zero_mul]
  · intro h
    exact absurd (Finset.mem_univ v) h

/-- **H04 (Theorem 4(b)), real form.** The actual pairing is negative semidefinite on
⊕_{v ∈ T} V_v. Hypothesis: A01 (`F`). -/
theorem faltingsHodge_vertical_negSemidef (u : FaltingsHodgeVerticalIndex T F → ℝ) :
    componentIntersection (faltingsHodgeVerticalMatrix S T F) u u ≤ 0 := by
  rw [faltingsHodge_vertical_eq_sum S T F u]
  exact Finset.sum_nonpos fun v _ => faltingsHodge_fibre_negSemidef S (F v.1) _

/-- On D = Σ_x z_x C_x + Σ_w r_w F_w the actual pairing is the vertical quadratic form of z;
the archimedean part does not contribute. -/
theorem faltingsHodge_vertical_pair_eq (z : FaltingsHodgeVerticalIndex T F → ℤ)
    (r : InfinitePlace K → ℝ) :
    S.pair (∑ x, z x • finitePrime (RR.Prime C) (InfinitePlace K) x.2.1 +
          includeInfinite (RR.Prime C) (InfinitePlace K) r)
        (∑ x, z x • finitePrime (RR.Prime C) (InfinitePlace K) x.2.1 +
          includeInfinite (RR.Prime C) (InfinitePlace K) r) =
      componentIntersection (faltingsHodgeVerticalMatrix S T F) (fun x => (z x : ℝ))
        (fun x => (z x : ℝ)) := by
  have hER : S.pair (∑ x, z x • finitePrime (RR.Prime C) (InfinitePlace K) x.2.1)
      (includeInfinite (RR.Prime C) (InfinitePlace K) r) = 0 := by
    rw [faltingsHodge_pair_sum_left S.toAdditiveIntersection]
    apply Finset.sum_eq_zero
    intro x _
    change (z x : ℝ) * S.pair (finitePrime (RR.Prime C) (InfinitePlace K) x.2.1)
      (includeInfinite (RR.Prime C) (InfinitePlace K) r) = 0
    rw [faltingsHodge_pair_vertical_includeInfinite S _ ((F x.1.1).vertical x.2) r, mul_zero]
  have hRR : S.pair (includeInfinite (RR.Prime C) (InfinitePlace K) r)
      (includeInfinite (RR.Prime C) (InfinitePlace K) r) = 0 := by
    rw [S.pair_includeInfinite]
    change finiteGenericDegree _ 0 * _ = 0
    simp only [finiteGenericDegree, Finsupp.sum_zero_index, zero_mul]
  rw [S.toAdditiveIntersection.add_left, S.add_right, S.add_right, hER,
    S.symm (includeInfinite (RR.Prime C) (InfinitePlace K) r), hER, hRR, add_zero, add_zero,
    add_zero]
  exact faltingsHodge_pair_sum_sum S.toAdditiveIntersection _ z

/-- **H04 (Theorem 4(b)), integral form.** (D, D) ≤ 0 for every
D = Σ_x z_x C_x + Σ_w r_w F_w in V = ⊕_{v ∈ T ∪ S_∞} V_v. Hypothesis: A01 (`F`). -/
theorem faltingsHodge_vertical_pair_nonpos (z : FaltingsHodgeVerticalIndex T F → ℤ)
    (r : InfinitePlace K → ℝ) :
    S.pair (∑ x, z x • finitePrime (RR.Prime C) (InfinitePlace K) x.2.1 +
          includeInfinite (RR.Prime C) (InfinitePlace K) r)
        (∑ x, z x • finitePrime (RR.Prime C) (InfinitePlace K) x.2.1 +
          includeInfinite (RR.Prime C) (InfinitePlace K) r) ≤ 0 := by
  rw [faltingsHodge_vertical_pair_eq S T F z r]
  exact faltingsHodge_vertical_negSemidef S T F _

end ArithCoh.Faltings.Hodge
