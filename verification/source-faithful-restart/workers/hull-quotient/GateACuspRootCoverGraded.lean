import GateACuspRootCoverSheaf

/-!
# Gate A3: the glued cusp root cover is the graded algebra `⊕_{k<N} L^{⊗-k}` (abstract)

Continues `GateACuspRootCover`/`GateACuspRootCoverSheaf`. Let `L` be the line with cocycle `c`
and `L^{⊗-k}` the Oka twist of `𝒪_Y` by `(c⁻¹)^k` (`negLine k`). For `0 < N`:

* the coordinate `c_k` of `t^k` transforms under the chart change `t_j = g_ji t_i` by `g_ji^k`
  (`coord_chartChange`); hence for every `r ∈ rootCover W` the family of `k`-th coordinates is a
  section of `L^{⊗-k}` over `W` (`gradedComp`);
* **graded decomposition**: `r ↦ (gradedComp k r)_{k<N}` is an additive bijection
  `rootCover W ≃+ ∏_{k<N} Γ(W, L^{⊗-k})` (`gradedEquiv`), linear over `Γ(Y, W)` through the
  structure map (`gradedComp_structureMap_mul`), compatible with restriction
  (`gradedComp_res`), and the cover action `t ↦ ζ t` acts on the `k`-th piece by `ζ^k`
  (`gradedComp_coverAction`).

So the glued root cover is the relative graded root algebra `⊕_{k<N} L^{⊗-k}` (multiplication
through the section `θ` of `L^{⊗N}`), i.e. the standard cyclic cover attached to `θ`.

SCOPE: abstract. No identification with EtTh's `R_N` is claimed here.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial

universe u

namespace Iut.SourceFaithful.GateACuspRootCover

open GateACuspRootAlgebra GateACuspRootSymmetry

variable {Y : LocallyRingedSpace.{u}} {ι : Type} {V : ι → Opens Y.toPresheafedSpace} {N : ℕ}

namespace CuspSectionData

variable (S : CuspSectionData V N) {W : Opens Y.toPresheafedSpace}

/-- The line `L^{⊗-k}`: the twist of `𝒪_Y` by `(c⁻¹)^k`. -/
def negLine (k : ℕ) : SheafOfModules.{u} Y.ringSheaf :=
  LocallyRingedSpace.modTwist (SheafOfModules.unit Y.ringSheaf) (S.c⁻¹ ^ k)

theorem negCocycle_g (k : ℕ) (i j : ι) :
    (S.c⁻¹ ^ k).g i j = ρ (show V i ⊓ V j ≤ V j ⊓ V i by order) (S.c.g j i) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ, pow_succ, LocallyRingedSpace.ModCocycle.mul_g, ih]; rfl

/-! ### Coordinates under chart change -/

theorem chartChange_mk (i j : ι) {O O' : Opens Y.toPresheafedSpace} (hO : O ≤ V j)
    (h' : O' ≤ O) (hij : O' ≤ V j ⊓ V i) (p : (Γy Y O)[X]) :
    S.chartChange i j hO h' hij (AdjoinRoot.mk _ p) =
      AdjoinRoot.mk _ ((p.map (ρ h')).comp (C (S.gr j i hij) * X)) := by
  have : (S.chartChange i j hO h' hij).comp (AdjoinRoot.mk _) =
      (AdjoinRoot.mk (X ^ N - C (S.θr i (hij.trans inf_le_right)))).comp
        ((compRingHom (C (S.gr j i hij) * X)).comp (mapRingHom (ρ h'))) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_C, chartChange_of, coe_mapRingHom, map_C,
        coe_compRingHom, C_comp]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, chartChange_root, coe_mapRingHom, map_X,
        coe_compRingHom, X_comp, map_mul, AdjoinRoot.mk_C]
  exact congrArg (fun φ => φ p) this

/-- **Coordinates transform by powers of the transition**: `c_k^{(i)} = g_ji^k · c_k^{(j)}`. -/
theorem coord_chartChange (hN : 0 < N) (i j : ι) {O O' : Opens Y.toPresheafedSpace}
    (hO : O ≤ V j) (h' : O' ≤ O) (hij : O' ≤ V j ⊓ V i) (x : S.LocalAlg j hO) (k : ℕ) :
    (S.coord hN i (hij.trans inf_le_right) (S.chartChange i j hO h' hij x)).coeff k =
      ρ h' ((S.coord hN j hO x).coeff k) * S.gr j i hij ^ k := by
  conv_lhs => rw [← S.mk_coord hN j hO x]
  rw [chartChange_mk, coord_mk, modByMonic_eq_self_of_lt hN, comp_C_mul_X_coeff, coeff_map]
  refine lt_of_le_of_lt natDegree_comp_le ?_
  have h1 : (C (S.gr j i hij) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc ((S.coord hN j hO x).map (ρ h')).natDegree * (C (S.gr j i hij) * X).natDegree
      ≤ (S.coord hN j hO x).natDegree * 1 :=
        Nat.mul_le_mul natDegree_map_le h1
    _ < N := by rw [mul_one]; exact S.coord_natDegree_lt hN j hO x

theorem coord_localRes_coeff (hN : 0 < N) (i : ι) {O O' : Opens Y.toPresheafedSpace}
    (h : O ≤ V i) (h' : O' ≤ O) (x : S.LocalAlg i h) (k : ℕ) :
    (S.coord hN i (h'.trans h) (S.localRes i h h' x)).coeff k = ρ h' ((S.coord hN i h x).coeff k) := by
  rw [coord_localRes, coeff_map]

/-! ### The graded components -/

/-- The `k`-th coordinate of the `i`-th component of `r ∈ rootCover W`. -/
def compCoeff (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace} (r : ∀ i, S.Comp W i)
    (i : ι) : Γy Y (W ⊓ V i) :=
  (S.coord hN i inf_le_right (r i)).coeff k

theorem compCoeff_compat (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace}
    {r : ∀ i, S.Comp W i} (hr : r ∈ S.rootCover W) (i j : ι) :
    ρ (show W ⊓ (V i ⊓ V j) ≤ W ⊓ V i by order) (S.compCoeff hN k r i) =
      ρ (show W ⊓ (V i ⊓ V j) ≤ V i ⊓ V j by order) ((S.c⁻¹ ^ k).g i j) *
        ρ (show W ⊓ (V i ⊓ V j) ≤ W ⊓ V j by order) (S.compCoeff hN k r j) := by
  have e := congrArg (fun z => (S.coord hN i _ z).coeff k) ((S.mem_rootCover r).1 hr i j)
  simp only [leftMap, rightMap] at e
  rw [coord_localRes_coeff, coord_chartChange] at e
  have e' := congrArg (ρ (show W ⊓ (V i ⊓ V j) ≤ W ⊓ V i ⊓ V j by order)) e
  rw [map_mul, map_pow, ρ_comp_apply, ρ_comp_apply, gr_res] at e'
  rw [compCoeff, compCoeff, e', negCocycle_g, map_pow, ρ_comp_apply, mul_comm]
  rfl

/-- **The `k`-th graded component of `r`, a section of `L^{⊗-k}` over `W`.** -/
def gradedComp (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace} (r : S.rootCover W) :
    (S.negLine k).val.obj (op W) :=
  LocallyRingedSpace.modTwistMk (S.compCoeff hN k (r : ∀ i, S.Comp W i))
    (fun i j => S.compCoeff_compat hN k r.2 i j)

theorem gradedComp_comp (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace}
    (r : S.rootCover W) (i : ι) :
    LocallyRingedSpace.modTwistComp (S.gradedComp hN k r) i =
      S.compCoeff hN k (r : ∀ i, S.Comp W i) i := rfl

theorem gradedComp_add (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace}
    (r s : S.rootCover W) :
    S.gradedComp hN k (r + s) = S.gradedComp hN k r + S.gradedComp hN k s := by
  refine LocallyRingedSpace.modTwist_ext fun i => ?_
  have : S.compCoeff hN k ((r + s : S.rootCover W) : ∀ i, S.Comp W i) i =
      S.compCoeff hN k (r : ∀ i, S.Comp W i) i + S.compCoeff hN k (s : ∀ i, S.Comp W i) i := by
    simp only [compCoeff, coord, Subring.coe_add, Pi.add_apply, map_add, coeff_add]
  exact this

/-- **Linearity over `Γ(Y, W)`** through the structure map. -/
theorem gradedComp_structureMap_mul (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace}
    (a : Γy Y W) (r : S.rootCover W) :
    S.gradedComp hN k (S.structureMap W a * r) = a • S.gradedComp hN k r := by
  refine LocallyRingedSpace.modTwist_ext fun i => ?_
  have : S.compCoeff hN k ((S.structureMap W a * r : S.rootCover W) : ∀ i, S.Comp W i) i =
      ρ (inf_le_left : W ⊓ V i ≤ W) a * S.compCoeff hN k (r : ∀ i, S.Comp W i) i := by
    simp only [compCoeff, coord, Subring.coe_mul, Pi.mul_apply, structureMap_apply]
    rw [← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, coeff_smul]
    rfl
  exact this

/-- **Compatibility with restriction.** -/
theorem gradedComp_res (hN : 0 < N) (k : ℕ) {W W' : Opens Y.toPresheafedSpace} (h : W' ≤ W)
    (r : S.rootCover W) (i : ι) :
    LocallyRingedSpace.modTwistComp (S.gradedComp hN k (S.rootCoverRes h r)) i =
      ρ (show W' ⊓ V i ≤ W ⊓ V i by order)
        (LocallyRingedSpace.modTwistComp (S.gradedComp hN k r) i) := by
  rw [gradedComp_comp, gradedComp_comp, compCoeff, compCoeff, rootCoverRes_apply,
    coord_localRes_coeff]

/-- The cover action `t ↦ ζ t` multiplies the `k`-th graded piece by `ζ^k`. -/
theorem gradedComp_coverAction (hN : 0 < N) (k : ℕ) {W : Opens Y.toPresheafedSpace}
    (ζ : Γy Y W) (hζ : ζ ^ N = 1) (r : S.rootCover W) :
    S.gradedComp hN k (S.coverAction ζ hζ r) = (ζ ^ k) • S.gradedComp hN k r := by
  refine LocallyRingedSpace.modTwist_ext fun i => ?_
  suffices h : S.compCoeff hN k ((S.coverAction ζ hζ r : S.rootCover W) : ∀ i, S.Comp W i) i =
      ρ (inf_le_left : W ⊓ V i ≤ W) (ζ ^ k) * S.compCoeff hN k (r : ∀ i, S.Comp W i) i from h
  rw [compCoeff, compCoeff, coverAction_apply]
  have hb : S.compAction ζ hζ i = baseLift (RingHom.id _) (ρ (inf_le_left : W ⊓ V i ≤ W) ζ)
      (by rw [RingHom.id_apply, ρ_rootOfUnity ζ hζ, one_mul]) := by
    refine rootHom_ext (fun a => ?_) ?_
    · simp only [compAction, rootActionHom_of, baseLift_of, RingHom.id_apply]
    · simp only [compAction, rootActionHom_root, baseLift_root]
  rw [hb]
  conv_lhs => rw [← S.mk_coord hN i inf_le_right ((r : ∀ i, S.Comp W i) i)]
  have hc : ∀ p : (Γy Y (W ⊓ V i))[X], baseLift (RingHom.id _) (ρ (inf_le_left : W ⊓ V i ≤ W) ζ)
      (by rw [RingHom.id_apply, ρ_rootOfUnity ζ hζ, one_mul])
        (AdjoinRoot.mk (X ^ N - C (S.θr i (inf_le_right : W ⊓ V i ≤ V i))) p) =
      AdjoinRoot.mk _ (p.comp (C (ρ (inf_le_left : W ⊓ V i ≤ W) ζ) * X)) := by
    intro p
    have : (baseLift (RingHom.id _) (ρ (inf_le_left : W ⊓ V i ≤ W) ζ)
        (by rw [RingHom.id_apply, ρ_rootOfUnity ζ hζ, one_mul])).comp
          (AdjoinRoot.mk (X ^ N - C (S.θr i (inf_le_right : W ⊓ V i ≤ V i)))) =
        (AdjoinRoot.mk _).comp (compRingHom (C (ρ (inf_le_left : W ⊓ V i ≤ W) ζ) * X)) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.comp_apply, AdjoinRoot.mk_C, baseLift_of, RingHom.id_apply,
          coe_compRingHom, C_comp]
      · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, baseLift_root, coe_compRingHom, X_comp,
          map_mul, AdjoinRoot.mk_C]
    exact congrArg (fun φ => φ p) this
  rw [hc, coord_mk, modByMonic_eq_self_of_lt hN, comp_C_mul_X_coeff, mul_comm, ← map_pow]
  refine lt_of_le_of_lt natDegree_comp_le ?_
  have h1 : (C (ρ (inf_le_left : W ⊓ V i ≤ W) ζ) * X).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc _ ≤ (S.coord hN i inf_le_right ((r : ∀ i, S.Comp W i) i)).natDegree * 1 :=
        Nat.mul_le_mul le_rfl h1
    _ < N := by rw [mul_one]; exact S.coord_natDegree_lt hN i _ _

/-! ### The graded decomposition is bijective -/

/-- The polynomial `Σ_{k<N} a_k X^k`. -/
def polyOf {R : Type*} [CommRing R] (a : Fin N → R) : R[X] := ∑ k : Fin N, C (a k) * X ^ (k : ℕ)

theorem coeff_polyOf {R : Type*} [CommRing R] (a : Fin N → R) (k : Fin N) :
    (polyOf a).coeff k = a k := by
  rw [polyOf, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg (fun h => hb (Fin.ext h.symm))]
  · intro h; exact absurd (Finset.mem_univ k) h

theorem natDegree_polyOf_lt (hN : 0 < N) {R : Type*} [CommRing R] (a : Fin N → R) :
    (polyOf a).natDegree < N := by
  by_cases h0 : polyOf a = 0
  · rw [h0, natDegree_zero]; exact hN
  · rw [natDegree_lt_iff_degree_lt h0]
    exact degree_sum_fin_lt a

theorem polyOf_coeff {R : Type*} [CommRing R] (p : R[X]) (hp : p.natDegree < N) :
    polyOf (fun k : Fin N => p.coeff k) = p := by
  rw [polyOf, Fin.sum_univ_eq_sum_range (fun k => C (p.coeff k) * X ^ k) N]
  exact (as_sum_range_C_mul_X_pow' p hp).symm

/-- The `i`-th component of a section of `L^{⊗-k}`, as a section of `𝒪_Y`. -/
def secComp {k : ℕ} (s : (S.negLine k).val.obj (op W)) (i : ι) : Γy Y (W ⊓ V i) :=
  LocallyRingedSpace.modTwistComp s i

theorem secComp_compat {k : ℕ} (s : (S.negLine k).val.obj (op W)) (i j : ι) :
    ρ (show W ⊓ (V i ⊓ V j) ≤ W ⊓ V i by order) (S.secComp s i) =
      ρ (show W ⊓ (V i ⊓ V j) ≤ V i ⊓ V j by order) ((S.c⁻¹ ^ k).g i j) *
        ρ (show W ⊓ (V i ⊓ V j) ≤ W ⊓ V j by order) (S.secComp s j) :=
  LocallyRingedSpace.modTwistComp_compat s i j

/-- The component family of the glued element with graded pieces `s`. -/
def glueFam (s : ∀ k : Fin N, (S.negLine k).val.obj (op W)) : ∀ i, S.Comp W i :=
  fun i => AdjoinRoot.mk _
    (polyOf fun k : Fin N => S.secComp (s k) i)

theorem coord_glueFam (hN : 0 < N) (s : ∀ k : Fin N, (S.negLine k).val.obj (op W)) (i : ι) :
    S.coord hN i inf_le_right (S.glueFam s i) =
      polyOf fun k : Fin N => S.secComp (s k) i := by
  rw [glueFam, coord_mk, modByMonic_eq_self_of_lt hN _ _ (natDegree_polyOf_lt hN _)]

theorem glueFam_mem (hN : 0 < N) (s : ∀ k : Fin N, (S.negLine k).val.obj (op W)) :
    S.glueFam s ∈ S.rootCover W := by
  rw [mem_rootCover]
  intro i j
  refine S.localAlg_ext hN i _ (Polynomial.ext fun m => ?_)
  simp only [leftMap, rightMap]
  rw [coord_localRes_coeff, coord_chartChange, coord_glueFam, coord_glueFam]
  by_cases hm : m < N
  · have hk := coeff_polyOf (fun k : Fin N =>
      S.secComp (s k) i) ⟨m, hm⟩
    have hk' := coeff_polyOf (fun k : Fin N =>
      S.secComp (s k) j) ⟨m, hm⟩
    simp only at hk hk'
    rw [hk, hk']
    have hc := S.secComp_compat (s ⟨m, hm⟩) i j
    have hc' := congrArg (ρ (show W ⊓ V i ⊓ V j ≤ W ⊓ (V i ⊓ V j) by order)) hc
    rw [map_mul, ρ_comp_apply, ρ_comp_apply, ρ_comp_apply, negCocycle_g, map_pow,
      ρ_comp_apply] at hc'
    rw [hc', mul_comm]
    rfl
  · replace hm := not_lt.mp hm
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_polyOf_lt hN _).trans_le hm),
      coeff_eq_zero_of_natDegree_lt ((natDegree_polyOf_lt hN _).trans_le hm), map_zero,
      map_zero, zero_mul]

/-- The glued element of `rootCover W` with prescribed graded pieces. -/
def gradedGlue (hN : 0 < N) (s : ∀ k : Fin N, (S.negLine k).val.obj (op W)) : S.rootCover W :=
  ⟨S.glueFam s, S.glueFam_mem hN s⟩

theorem gradedComp_gradedGlue (hN : 0 < N) (s : ∀ k : Fin N, (S.negLine k).val.obj (op W))
    (k : Fin N) : S.gradedComp hN k (S.gradedGlue hN s) = s k := by
  refine LocallyRingedSpace.modTwist_ext fun i => ?_
  rw [gradedComp_comp, compCoeff]
  change (S.coord hN i inf_le_right (S.glueFam s i)).coeff k = _
  rw [coord_glueFam, coeff_polyOf]
  rfl

theorem gradedGlue_gradedComp (hN : 0 < N) (r : S.rootCover W) :
    S.gradedGlue hN (fun k => S.gradedComp hN k r) = r := by
  refine Subtype.ext (funext fun i => ?_)
  change AdjoinRoot.mk _ (polyOf fun k : Fin N =>
    (S.coord hN i inf_le_right ((r : ∀ i, S.Comp W i) i)).coeff k) = _
  rw [polyOf_coeff _ (S.coord_natDegree_lt hN i _ _), mk_coord]

/-- **Graded decomposition of the glued root cover**:
`rootCover W ≃+ ∏_{k<N} Γ(W, L^{⊗-k})`. -/
def gradedEquiv (hN : 0 < N) (W : Opens Y.toPresheafedSpace) :
    S.rootCover W ≃+ (∀ k : Fin N, (S.negLine k).val.obj (op W)) where
  toFun r k := S.gradedComp hN k r
  invFun s := S.gradedGlue hN s
  left_inv r := S.gradedGlue_gradedComp hN r
  right_inv s := funext fun k => S.gradedComp_gradedGlue hN s k
  map_add' r s := funext fun k => S.gradedComp_add hN k r s

end CuspSectionData

end Iut.SourceFaithful.GateACuspRootCover
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.coord_chartChange
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.gradedEquiv
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.gradedComp_structureMap_mul
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.gradedComp_res
#print axioms Iut.SourceFaithful.GateACuspRootCover.CuspSectionData.gradedComp_coverAction
