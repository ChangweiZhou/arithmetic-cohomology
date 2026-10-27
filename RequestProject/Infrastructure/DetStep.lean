import RequestProject.Infrastructure.DetSES
import RequestProject.Infrastructure.RankOneDet

/-!
# Determinant lines along the two clean regimes of a point step

General infrastructure over a nontrivial commutative ring `B`. Write `DetLine E F` for the line
`det F ⊗ (det E)^∨` (`F = H⁰`, `E = H¹`).

* `detCongr cE cF : DetLine E F ≃ DetLine E' F'` for isomorphisms `cE : E ≃ E'`, `cF : F ≃ F'`.
  `detCongr_gen`: for **every** pair of bases, `gen eb fb ↦ gen (cE eb) (cF fb)`.
* **Regime S** (`0 → N → M → L → 0`, `L` a line): `detStepS : DetLine E M ≃ DetLine E N ⊗ L`.
  `detStepS_gen`: for **every** splitting `s` of `N → M`, every pair of bases,
  `gen eb (s.top b) ↦ gen eb b ⊗ (image of s.ℓ)`.
* **Regime Z** (`0 → L → M' → M → 0`): `detStepZ : DetLine M F ≃ DetLine M' F ⊗ L`.
  `detStepZ_gen`: for **every** splitting `s` of `L → M'`, every basis `bL` of `L`, every
  basis `b = c ∘ s.ℓ` of `M`, and every basis `f` of `F`, `gen b f ↦ gen (s.top bL) f ⊗ bL`.

The isomorphisms are defined from one choice of the data; the characterizations show that they
do not depend on it.
-/

noncomputable section

open Module TensorProduct

namespace ArithCoh.Infrastructure

variable {B : Type*} [CommRing B] [Nontrivial B]

/-! ### Transport along isomorphisms -/

section Congr

variable {E E' F F' : Type*} [AddCommGroup E] [Module B E] [AddCommGroup E'] [Module B E']
  [AddCommGroup F] [Module B F] [AddCommGroup F'] [Module B F']

/-- A basis transported along an isomorphism, indexed by `Fin (finrank)`. -/
def mapB {M M' : Type*} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M']
    (c : M ≃ₗ[B] M') (b : Basis (Fin (finrank B M)) B M) : Basis (Fin (finrank B M')) B M' :=
  (b.map c).reindex (finCongr c.finrank_eq)

lemma mapB_apply {M M' : Type*} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M']
    (c : M ≃ₗ[B] M') (b : Basis (Fin (finrank B M)) B M) (i) :
    mapB c b i = c (b ((finCongr c.finrank_eq).symm i)) := by
  rw [mapB, Basis.reindex_apply, Basis.map_apply]

lemma mapB_det {M M' : Type*} [AddCommGroup M] [Module B M] [AddCommGroup M'] [Module B M']
    (c : M ≃ₗ[B] M') (b b' : Basis (Fin (finrank B M)) B M) :
    (mapB c b).det (mapB c b') = b.det b' := by
  rw [mapB, Basis.det_reindex, Basis.det_map]
  congr 1
  funext i
  simp [mapB_apply]

/-- **Transport of `DetLine` along isomorphisms.** -/
def detCongr (cE : E ≃ₗ[B] E') (cF : F ≃ₗ[B] F') (eb : Basis (Fin (finrank B E)) B E)
    (fb : Basis (Fin (finrank B F)) B F) : DetLine B E F ≃ₗ[B] DetLine B E' F' :=
  (genBasis eb fb).equiv (genBasis (mapB cE eb) (mapB cF fb)) (Equiv.refl _)

/-- **`detCongr` involves no choice**: `gen eb' fb' ↦ gen (cE eb') (cF fb')` for all bases. -/
theorem detCongr_gen (cE : E ≃ₗ[B] E') (cF : F ≃ₗ[B] F') (eb eb' : Basis (Fin (finrank B E)) B E)
    (fb fb' : Basis (Fin (finrank B F)) B F) :
    detCongr cE cF eb fb (gen eb' fb') = gen (mapB cE eb') (mapB cF fb') := by
  have h0 : detCongr cE cF eb fb (gen eb fb) = gen (mapB cE eb) (mapB cF fb) := by
    rw [← genBasis_apply eb fb 0, detCongr, Basis.equiv_apply, Equiv.refl_apply, genBasis_apply]
  rw [gen_change eb eb' fb fb', map_smul, h0, gen_change (mapB cE eb) (mapB cE eb') (mapB cF fb)
    (mapB cF fb'), mapB_det, mapB_det]

end Congr

/-! ### Regime S: `0 → N → M → L → 0` -/

section RegimeS

variable {E N M L : Type*} [AddCommGroup E] [Module B E] [AddCommGroup N] [Module B N]
  [AddCommGroup M] [Module B M] [AddCommGroup L] [Module B L]
  {a : N →ₗ[B] M} {b : M →ₗ[B] L} (ha : Function.Injective a) (hab : ∀ y, b (a y) = 0)
  (hker : ∀ x, b x = 0 → ∃ y, a y = x) (bL : Basis Unit B L)

include hab hker ha in
/-- The splitting of `a` attached to a lift `ℓ` of the generator of `L`. -/
def splitOfLift (ℓ : M) (hℓ : b ℓ = bL ()) : Split a 1 where
  ℓ _ := ℓ
  π := LinearMap.pi fun _ => bL.coord () ∘ₗ b
  π_u y := by funext j; simp [hab]
  π_ℓ j := by
    funext j'
    rw [Subsingleton.elim j' j]
    simp [hℓ]
  ker x hx := by
    apply hker
    have h := congrFun hx 0
    simp only [LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, Pi.zero_apply] at h
    rw [← bL.sum_repr (b x), Fintype.sum_unique]
    rw [Basis.coord_apply] at h
    rw [h, zero_smul]
  inj := ha

lemma eq_coord_smul (x : L) : x = bL.coord () x • bL () := by
  conv_lhs => rw [← bL.sum_repr x]
  rw [Fintype.sum_unique, Basis.coord_apply]

/-- **The determinant isomorphism of `0 → N → M → L → 0`**: `DetLine E M ≃ DetLine E N ⊗ L`. -/
def detStepS (eb : Basis (Fin (finrank B E)) B E) (b₀ : Basis (Fin (finrank B N)) B N) (ℓ : M)
    (hℓ : b ℓ = bL ()) : DetLine B E M ≃ₗ[B] DetLine B E N ⊗[B] L :=
  (genBasis eb ((splitOfLift ha hab hker bL ℓ hℓ).top b₀)).equiv
    ((genBasis eb b₀).tensorProduct bL) (Equiv.prodPUnit (Fin 1)).symm

lemma detStepS_ref (eb : Basis (Fin (finrank B E)) B E) (b₀ : Basis (Fin (finrank B N)) B N)
    (ℓ : M) (hℓ : b ℓ = bL ()) :
    detStepS ha hab hker bL eb b₀ ℓ hℓ (gen eb ((splitOfLift ha hab hker bL ℓ hℓ).top b₀)) =
      gen eb b₀ ⊗ₜ bL () := by
  rw [← genBasis_apply eb _ 0, detStepS, Basis.equiv_apply, Equiv.prodPUnit_symm_apply,
    Basis.tensorProduct_apply, genBasis_apply]

/-- **`detStepS` involves no choice**: for every splitting `s` of `a` and all bases,
`gen eb' (s.top b') ↦ gen eb' b' ⊗ b (s.ℓ 0)`. -/
theorem detStepS_gen (eb : Basis (Fin (finrank B E)) B E) (b₀ : Basis (Fin (finrank B N)) B N)
    (ℓ : M) (hℓ : b ℓ = bL ()) (s : Split a 1) (eb' : Basis (Fin (finrank B E)) B E)
    (b' : Basis (Fin (finrank B N)) B N) :
    detStepS ha hab hker bL eb b₀ ℓ hℓ (gen eb' (s.top b')) = gen eb' b' ⊗ₜ b (s.ℓ 0) := by
  set S0 := splitOfLift ha hab hker bL ℓ hℓ
  have hT := Split.top_det S0 s b₀ b'
  rw [Matrix.det_unique] at hT
  have hr : b (s.ℓ 0) = S0.π (s.ℓ 0) 0 • bL () := by
    rw [eq_coord_smul bL (b (s.ℓ 0))]
    rfl
  rw [gen_change eb eb' (S0.top b₀) (s.top b'), map_smul, detStepS_ref, hr,
    gen_change eb eb' b₀ b', TensorProduct.smul_tmul_smul, hT]
  congr 1
  simp only [Matrix.of_apply]
  rw [show (default : Fin 1) = 0 from rfl]
  ring

end RegimeS

/-! ### Regime Z: `0 → L → M' → M → 0` -/

section RegimeZ

variable {F L M' M : Type*} [AddCommGroup F] [Module B F] [AddCommGroup L] [Module B L]
  [AddCommGroup M'] [Module B M'] [AddCommGroup M] [Module B M]
  {δ : L →ₗ[B] M'} {c : M' →ₗ[B] M} (hc : Function.Surjective c) (hcδ : ∀ y, c (δ y) = 0)
  (hkerc : ∀ x, c x = 0 → ∃ y, δ y = x)

variable {m : ℕ}

include hc hcδ hkerc in
lemma splitBasis_li (s : Split δ m) : LinearIndependent B (fun j => c (s.ℓ j)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : c (∑ j, g j • s.ℓ j) = 0 := by rw [map_sum]; simpa only [map_smul] using hg
  obtain ⟨y, hy⟩ := hkerc _ h0
  have := congrArg s.π hy
  rw [s.π_u, map_sum] at this
  simp only [map_smul, s.π_ℓ] at this
  intro j
  have hj := congrFun this j
  simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hj
  exact hj.symm

include hc hcδ hkerc in
lemma splitBasis_sp (s : Split δ m) : ⊤ ≤ Submodule.span B (Set.range fun j => c (s.ℓ j)) := by
  intro x _
  obtain ⟨x', rfl⟩ := hc x
  obtain ⟨y, hy⟩ := s.decomp x'
  rw [hy, map_add, hcδ, zero_add, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The basis `c ∘ s.ℓ` of `M`. -/
def splitBasis (s : Split δ m) : Basis (Fin m) B M :=
  Basis.mk (splitBasis_li hc hcδ hkerc s) (splitBasis_sp hc hcδ hkerc s)

lemma splitBasis_apply (s : Split δ m) (j) : splitBasis hc hcδ hkerc s j = c (s.ℓ j) := by
  rw [splitBasis, Basis.mk_apply]

lemma splitBasis_repr (s : Split δ m) (x : M') (i) :
    (splitBasis hc hcδ hkerc s).repr (c x) i = s.π x i := by
  obtain ⟨y, hy⟩ := s.decomp x
  conv_lhs => rw [hy, map_add, hcδ, zero_add, map_sum]
  simp only [map_smul, ← splitBasis_apply hc hcδ hkerc s, map_sum, Basis.repr_self,
    Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

variable (bL : Basis Unit B L)

omit [AddCommGroup F] [Module B F] [AddCommGroup M'] [Module B M'] [AddCommGroup M] [Module B M] in
lemma finrank_line (bL : Basis Unit B L) : finrank B L = 1 := by
  rw [finrank_eq_card_basis bL, Fintype.card_unit]

/-- `bL`, indexed by `Fin (finrank)`. -/
def topL : Basis (Fin (finrank B L)) B L :=
  bL.reindex ((Equiv.ofUnique Unit (Fin 1)).trans (finCongr (finrank_line bL).symm))

lemma topL_apply (i) : topL bL i = bL () := by
  rw [topL, Basis.reindex_apply]

/-- **The determinant isomorphism of `0 → L → M' → M → 0`**: `DetLine M F ≃ DetLine M' F ⊗ L`. -/
def detStepZ (s₀ : Split δ (finrank B M)) (f₀ : Basis (Fin (finrank B F)) B F) :
    DetLine B M F ≃ₗ[B] DetLine B M' F ⊗[B] L :=
  (genBasis (splitBasis hc hcδ hkerc s₀) f₀).equiv
    ((genBasis (s₀.top (topL bL)) f₀).tensorProduct bL) (Equiv.prodPUnit (Fin 1)).symm

lemma detStepZ_ref (s₀ : Split δ (finrank B M)) (f₀ : Basis (Fin (finrank B F)) B F) :
    detStepZ hc hcδ hkerc bL s₀ f₀ (gen (splitBasis hc hcδ hkerc s₀) f₀) =
      gen (s₀.top (topL bL)) f₀ ⊗ₜ bL () := by
  rw [← genBasis_apply _ f₀ 0, detStepZ, Basis.equiv_apply, Equiv.prodPUnit_symm_apply,
    Basis.tensorProduct_apply, genBasis_apply]

/-- **`detStepZ` involves no choice**: for every splitting `s` of `δ`, every basis `bL'` of `L`,
every basis `b` of `M` with `b = c ∘ s.ℓ`, and every basis `f` of `F`,
`gen b f ↦ gen (s.top bL') f ⊗ bL'`. -/
theorem detStepZ_gen (s₀ : Split δ (finrank B M)) (f₀ : Basis (Fin (finrank B F)) B F)
    (s : Split δ (finrank B M)) (bL' : Basis (Fin (finrank B L)) B L)
    (b : Basis (Fin (finrank B M)) B M) (hb : ∀ j, b j = c (s.ℓ j))
    (f : Basis (Fin (finrank B F)) B F) :
    detStepZ hc hcδ hkerc bL s₀ f₀ (gen b f) =
      gen (s.top bL') f ⊗ₜ bL' (Fin.cast (finrank_line bL).symm 0) := by
  set B0 := splitBasis hc hcδ hkerc s₀
  set T0 := s₀.top (topL bL)
  set D := (Matrix.of fun i j => s₀.π (s.ℓ j) i).det
  have hBD : B0.det b = D := by
    rw [Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, hb, splitBasis_repr, Matrix.of_apply]
  have hT := Split.top_det s₀ s (topL bL) bL'
  set c3 := (topL bL).det bL'
  have hc3 : bL' (Fin.cast (finrank_line bL).symm 0) = c3 • bL () := by
    rw [show c3 = _ from det_rank_one (finrank_line bL) (topL bL) bL']
    haveI : Subsingleton (Fin (finrank B L)) := by rw [finrank_line bL]; infer_instance
    conv_lhs => rw [← (topL bL).sum_repr (bL' _)]
    rw [Finset.sum_eq_single (Fin.cast (finrank_line bL).symm 0)
      (fun i _ hi => absurd (Subsingleton.elim i _) hi) (fun h => absurd (Finset.mem_univ _) h),
      topL_apply]
  have h1 := Basis_det_mul_det b B0
  have h2 := Basis_det_mul_det (s.top bL') T0
  rw [gen_change B0 b f₀ f, map_smul, detStepZ_ref, gen_change T0 (s.top bL') f₀ f, hc3,
    TensorProduct.smul_tmul_smul]
  congr 1
  rw [show T0.det (s.top bL') = c3 * D from hT] at h2
  rw [hBD] at h1
  linear_combination f₀.det f * ((s.top bL').det T0 * c3 * h1 - b.det B0 * h2)

end RegimeZ

end ArithCoh.Infrastructure
