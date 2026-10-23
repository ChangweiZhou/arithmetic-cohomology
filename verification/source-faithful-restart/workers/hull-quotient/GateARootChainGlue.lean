import GateANodeRootFormalOverlap
import FormalSchemes.TateChainGlue

/-!
# Gate A3(b): gluing formal root charts along the Tate annulus chain into a formal scheme

The vendored formal Tate chain is glued from the annulus nodes `U_i = Spf A`
(`A = annulusAlgebra R I q`) along the overlaps `D(x) ⊆ U_i` and `D(y) ⊆ U_{i+1}`
(`FormalSchemes.TateChainGlue`, `FormalSchemes.TateChainInvGlue`), with empty
triple overlaps.

This module glues the formal root charts on the same nodes in the same way. It takes as input
`RootChainData`, which consists of:
* node coefficients `θ : ℤ → A` (no unit assumption: on the actual chain they vanish on the cusps);
* a pair of mutually inverse adic ring maps `τ : A{1/y} → A{1/x}` and `τ⁻¹`, the ring-level overlap
  transition;
* unit multipliers `v_i ∈ A{1/x}ˣ` satisfying the root-coefficient transition law
  `τ(θ_{i+1}|_y) = v_i^N · θ_i|_x` (which is the cusp-section law `θ_i = g^N θ_{i+1}` with
  `v_i = g^{-1}`).

From this it constructs:
* `glueData'` / `lrsGlueData` / `formalGlueData`: the `ℤ`-indexed glue datum. The patches are
  `Spf A[t]/(t^N - θ_i)` and the overlaps are the root charts over `D(x)` and `D(y)`. The
  inclusions are open immersions by `GateANodeRootFormalOverlap`, and the transitions are the
  isomorphisms `lift(τ, v_i)` (`GateACuspRootFormalChart.isIso_formalBaseLift`). Distinct triple
  overlaps are empty because the root overlap charts lie over the chain's overlap charts, whose
  loci `D(x)` and `D(y)` are disjoint (`F_range_disjoint`).
* `rootChainCover`: **the glued formal scheme**. It is a represented (non-affine) formal root
  cover assembled from the finite local root algebras. Being a formal scheme is proved here,
  not assumed.

SCOPE (honest boundary). The data `τ, v_i, θ_i` are inputs. This module does NOT prove that the
actual chain's transition `annulusChartTransitionInvSpf` is induced by a given `τ`, or that the
actual signed cusp coefficients satisfy the law for explicit `v_i`. Those are the remaining
instantiation obligations on the original source. It also does not construct the structure
morphism to the glued chain, and does not identify anything with EtTh's `R_N`/`Y_N`, the second
action, all-`N` coherence, `H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateARootChainGlue

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap

variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (N : ℕ)

/-- The ideal of definition of the annulus node. -/
abbrev J := annulusIdealOfDefinition R I q
/-- The `x`-overlap ring `A{1/x}`. -/
abbrev Ax := awayCompletion (J R I q) (overlapX R I q)
/-- The `y`-overlap ring `A{1/y}`. -/
abbrev Ay := awayCompletion (J R I q) (overlapY R I q)
/-- Its ideal of definition. -/
abbrev Jx : Ideal (Ax R I q) := awayCompletionIdeal (J R I q) (overlapX R I q)
/-- Its ideal of definition. -/
abbrev Jy : Ideal (Ay R I q) := awayCompletionIdeal (J R I q) (overlapY R I q)
/-- Restriction to the `x`-overlap. -/
abbrev jx : annulusAlgebra R I q →+* Ax R I q := awayCompletionHom (J R I q) (overlapX R I q)
/-- Restriction to the `y`-overlap. -/
abbrev jy : annulusAlgebra R I q →+* Ay R I q := awayCompletionHom (J R I q) (overlapY R I q)

/-- **Gluing data for the formal root cover along the chain**: node coefficients, the ring-level
overlap transition and the root multipliers. -/
structure RootChainData where
  /-- the node coefficients `θ_i` (sections of `L^{⊗N}` in the node trivializations) -/
  θ : ℤ → annulusAlgebra R I q
  /-- the ring-level overlap transition `A{1/y} → A{1/x}` -/
  τ : Ay R I q →+* Ax R I q
  /-- its inverse -/
  τinv : Ax R I q →+* Ay R I q
  adic : IsAdicHom (Jy R I q) (Jx R I q) τ
  adic_inv : IsAdicHom (Jx R I q) (Jy R I q) τinv
  left_inv : τinv.comp τ = RingHom.id _
  right_inv : τ.comp τinv = RingHom.id _
  /-- the root multipliers -/
  v : ℤ → (Ax R I q)ˣ
  /-- the root-coefficient transition law on the overlap -/
  coeff : ∀ i, τ (jy R I q (θ (i + 1))) = (v i : Ax R I q) ^ N * jx R I q (θ i)

variable {R I q N} (D : RootChainData R I q N)

namespace RootChainData

theorem coeff_inv (i : ℤ) :
    D.τinv (jx R I q (D.θ i)) =
      D.τinv ((↑(D.v i)⁻¹ : Ax R I q)) ^ N * jy R I q (D.θ (i + 1)) := by
  have h := congrArg D.τinv (D.coeff i)
  rw [map_mul, map_pow, ← RingHom.comp_apply D.τinv D.τ, D.left_inv, RingHom.id_apply] at h
  rw [h, ← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, one_mul]

theorem mult_left (i : ℤ) :
    D.τinv (D.v i : Ax R I q) * D.τinv ((↑(D.v i)⁻¹ : Ax R I q)) = 1 := by
  rw [← map_mul, Units.mul_inv, map_one]

theorem mult_right (i : ℤ) :
    D.τ (D.τinv ((↑(D.v i)⁻¹ : Ax R I q))) * (D.v i : Ax R I q) = 1 := by
  rw [← RingHom.comp_apply D.τ D.τinv, D.right_inv, RingHom.id_apply, Units.inv_mul]

/-- The patch `Spf A[t]/(t^N - θ_i)`. -/
abbrev U (i : ℤ) : LocallyRingedSpace.{u} := locallyRingedSpaceObj (rootIdeal (J R I q) (D.θ i) N)
/-- The root chart over the `x`-overlap of node `i`. -/
abbrev Vx (i : ℤ) : LocallyRingedSpace.{u} :=
  locallyRingedSpaceObj (rootIdeal (Jx R I q) (jx R I q (D.θ i)) N)
/-- The root chart over the `y`-overlap of node `i`. -/
abbrev Vy (i : ℤ) : LocallyRingedSpace.{u} :=
  locallyRingedSpaceObj (rootIdeal (Jy R I q) (jy R I q (D.θ i)) N)

/-- The `x`-overlap inclusion. -/
abbrev fX (i : ℤ) : D.Vx i ⟶ D.U i := overlapRootChartX R I q (D.θ i) N
/-- The `y`-overlap inclusion. -/
abbrev fY (i : ℤ) : D.Vy i ⟶ D.U i := overlapRootChartY R I q (D.θ i) N

/-- The overlap `V(i, j)`. -/
def V (i j : ULift.{u} ℤ) : LocallyRingedSpace.{u} :=
  if j.down - i.down = 1 then D.Vx i.down
  else if j.down - i.down = -1 then D.Vy i.down
  else ∅

theorem V_forward {i j : ULift.{u} ℤ} (h : j.down - i.down = 1) : D.V i j = D.Vx i.down := by
  simp [V, h]

theorem V_backward {i j : ULift.{u} ℤ} (h : j.down - i.down = -1) : D.V i j = D.Vy i.down := by
  simp [V, h]

theorem V_far {i j : ULift.{u} ℤ} (h1 : j.down - i.down ≠ 1) (h2 : j.down - i.down ≠ -1) :
    D.V i j = ∅ := by
  simp [V, h1, h2]

/-- The inclusion `V(i, j) ⟶ U_i`. -/
def F (i j : ULift.{u} ℤ) : D.V i j ⟶ D.U i.down :=
  if h1 : j.down - i.down = 1 then eqToHom (D.V_forward h1) ≫ D.fX i.down
  else if h2 : j.down - i.down = -1 then eqToHom (D.V_backward h2) ≫ D.fY i.down
  else eqToHom (D.V_far h1 h2) ≫ LocallyRingedSpace.emptyTo _

theorem F_forward {i j : ULift.{u} ℤ} (h : j.down - i.down = 1) :
    D.F i j = eqToHom (D.V_forward h) ≫ D.fX i.down := by
  simp only [F, dif_pos h]

theorem F_backward {i j : ULift.{u} ℤ} (h : j.down - i.down = -1) :
    D.F i j = eqToHom (D.V_backward h) ≫ D.fY i.down := by
  have h1 : j.down - i.down ≠ 1 := by omega
  simp only [F, dif_neg h1, dif_pos h]

theorem F_far {i j : ULift.{u} ℤ} (h1 : j.down - i.down ≠ 1) (h2 : j.down - i.down ≠ -1) :
    D.F i j = eqToHom (D.V_far h1 h2) ≫ LocallyRingedSpace.emptyTo _ := by
  simp only [F, dif_neg h1, dif_neg h2]

/-- **Every inclusion is an open immersion.** -/
theorem F_isOpenImmersion (hI : I.FG) (hN : 0 < N) (i j : ULift.{u} ℤ) :
    LocallyRingedSpace.IsOpenImmersion (D.F i j) := by
  by_cases h1 : j.down - i.down = 1
  · rw [D.F_forward h1]
    haveI := isOpenImmersion_overlapRootChartX R I q (D.θ i.down) N hI hN
    infer_instance
  · by_cases h2 : j.down - i.down = -1
    · rw [D.F_backward h2]
      haveI := isOpenImmersion_overlapRootChartY R I q (D.θ i.down) N hI hN
      infer_instance
    · rw [D.F_far h1 h2]
      haveI : IsEmpty (D.V i j) := (D.V_far h1 h2) ▸ inferInstance
      infer_instance

/-- **The root transition** `Spf A{1/x}[t]/(t^N-θ_i) ≅ Spf A{1/y}[t]/(t^N-θ_{i+1})`. -/
def tFwd (i : ℤ) : D.Vx i ≅ D.Vy (i + 1) :=
  haveI := isIso_formalBaseLift (Jy R I q) (Jx R I q) D.τ D.τinv D.adic D.adic_inv
    (D.v i : Ax R I q) (D.τinv ((↑(D.v i)⁻¹ : Ax R I q))) (D.coeff i) (D.coeff_inv i)
    D.left_inv D.right_inv (D.mult_left i) (D.mult_right i)
  asIso (formalBaseLift (Jy R I q) (Jx R I q) D.τ D.adic (D.v i : Ax R I q) (D.coeff i))

/-- The transition `V(i, j) ⟶ V(j, i)`. -/
def T (i j : ULift.{u} ℤ) : D.V i j ⟶ D.V j i :=
  if h1 : j.down - i.down = 1 then
    eqToHom (D.V_forward h1) ≫ (D.tFwd i.down).hom ≫
      eqToHom ((congrArg D.Vy (by omega : i.down + 1 = j.down)).trans
        (D.V_backward (i := j) (j := i) (by omega)).symm)
  else if h2 : j.down - i.down = -1 then
    eqToHom (D.V_backward h2) ≫ eqToHom (congrArg D.Vy (by omega : i.down = j.down + 1)) ≫
      (D.tFwd j.down).inv ≫ eqToHom (D.V_forward (i := j) (j := i) (by omega)).symm
  else
    eqToHom (D.V_far h1 h2) ≫ LocallyRingedSpace.emptyTo _ ≫
      eqToHom (D.V_far (i := j) (j := i) (by omega) (by omega)).symm

/-- Ranges of morphisms lying over morphisms with disjoint ranges are disjoint. -/
theorem disjoint_range_of_over {X X' Uo Y Y' B : LocallyRingedSpace.{u}} (a : X ⟶ Uo)
    (a' : X' ⟶ Uo) (s : Uo ⟶ B) (b : X ⟶ Y) (c : Y ⟶ B) (b' : X' ⟶ Y') (c' : Y' ⟶ B)
    (h : a ≫ s = b ≫ c) (h' : a' ≫ s = b' ≫ c')
    (H : Disjoint (Set.range c.base) (Set.range c'.base)) :
    Disjoint (Set.range a.base) (Set.range a'.base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have e1 : (a ≫ s).base x = (b ≫ c).base x := by rw [h]
  have e2 : (a' ≫ s).base y = (b' ≫ c').base y := by rw [h']
  simp only [LocallyRingedSpace.comp_base, TopCat.comp_app] at e1 e2
  rw [hy] at e2
  exact Set.disjoint_left.mp H ⟨b.base x, e1.symm⟩ ⟨b'.base y, e2.symm.trans rfl⟩

/-- The `x`- and `y`-overlap root charts of a node have disjoint images. -/
theorem fX_fY_disjoint (hq : q ∈ I) (hI : I.FG) (i : ℤ) :
    Disjoint (Set.range (D.fX i).base) (Set.range (D.fY i).base) :=
  disjoint_range_of_over _ _ _ _ _ _ _ (overlapRootChartX_over R I q (D.θ i) N)
    (overlapRootChartY_over R I q (D.θ i) N) (annulusOverlapChart_range_disjoint R I q hq hI)

/-- **Distinct triple overlaps are empty**: the legs have disjoint ranges. -/
theorem F_range_disjoint (hq : q ∈ I) (hI : I.FG) {i j k : ULift.{u} ℤ} (hjk : j ≠ k) :
    Disjoint (Set.range (D.F i j).base) (Set.range (D.F i k).base) := by
  by_cases h1j : j.down - i.down = 1
  · by_cases h1k : k.down - i.down = 1
    · exact absurd (ULift.down_injective (show j.down = k.down by omega)) hjk
    · by_cases h2k : k.down - i.down = -1
      · rw [D.F_forward h1j, D.F_backward h2k,
          LocallyRingedSpace.range_eqToHom_comp_base, LocallyRingedSpace.range_eqToHom_comp_base]
        exact D.fX_fY_disjoint hq hI i.down
      · rw [D.F_far h1k h2k, LocallyRingedSpace.range_eqToHom_comp_base, range_emptyTo_empty]
        exact Set.disjoint_right.mpr fun a ha => ha.elim
  · by_cases h2j : j.down - i.down = -1
    · by_cases h1k : k.down - i.down = 1
      · rw [D.F_backward h2j, D.F_forward h1k,
          LocallyRingedSpace.range_eqToHom_comp_base, LocallyRingedSpace.range_eqToHom_comp_base]
        exact (D.fX_fY_disjoint hq hI i.down).symm
      · by_cases h2k : k.down - i.down = -1
        · exact absurd (ULift.down_injective (show j.down = k.down by omega)) hjk
        · rw [D.F_far h1k h2k, LocallyRingedSpace.range_eqToHom_comp_base, range_emptyTo_empty]
          exact Set.disjoint_right.mpr fun a ha => ha.elim
    · rw [D.F_far h1j h2j, LocallyRingedSpace.range_eqToHom_comp_base, range_emptyTo_empty]
      exact Set.disjoint_left.mpr fun a ha => ha.elim

theorem isEmpty_pullbackF (hq : q ∈ I) (hI : I.FG) (i : ULift.{u} ℤ) {j k : ULift.{u} ℤ}
    (hjk : j ≠ k) [HasPullback (D.F i j) (D.F i k)] :
    IsEmpty (pullback (D.F i j) (D.F i k) : LocallyRingedSpace.{u}) :=
  LocallyRingedSpace.isEmpty_pullback _ _ (D.F_range_disjoint hq hI hjk)

/-- **The `ℤ`-indexed glue datum of the formal root cover along the chain.** -/
def glueData' (hq : q ∈ I) (hI : I.FG) (hN : 0 < N) :
    CategoryTheory.GlueData' LocallyRingedSpace.{u} where
  J := ULift.{u} ℤ
  U := fun i => D.U i.down
  V := fun i j _ => D.V i j
  f := fun i j _ => D.F i j
  f_mono := fun i j _ => by haveI := D.F_isOpenImmersion hI hN i j; infer_instance
  f_hasPullback := fun i j k _ _ =>
    haveI := D.F_isOpenImmersion hI hN i j
    inferInstance
  t := fun i j _ => D.T i j
  t' := fun i j k _ _ hjk => by
    haveI := D.F_isOpenImmersion hI hN i j
    haveI := D.isEmpty_pullbackF hq hI i hjk
    exact (LocallyRingedSpace.isInitialOfIsEmpty).to _
  t_fac := fun i j k _ _ hjk => by
    haveI := D.F_isOpenImmersion hI hN i j
    haveI := D.isEmpty_pullbackF hq hI i hjk
    exact (LocallyRingedSpace.isInitialOfIsEmpty).hom_ext _ _
  t_inv := fun i j hij => by
    by_cases h1 : j.down - i.down = 1
    · have h2j : i.down - j.down = -1 := by omega
      rw [T, dif_pos h1, T, dif_neg (show i.down - j.down ≠ 1 by omega), dif_pos h2j]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        Iso.hom_inv_id_assoc, eqToHom_trans_assoc]
    · by_cases h2 : j.down - i.down = -1
      · have h1j : i.down - j.down = 1 := by omega
        rw [T, dif_neg h1, dif_pos h2, T, dif_pos h1j]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
          Iso.inv_hom_id_assoc, eqToHom_trans_assoc]
      · rw [T, dif_neg h1, dif_neg h2]
        haveI : IsEmpty (D.V i j) := (D.V_far h1 h2) ▸ inferInstance
        exact (LocallyRingedSpace.isInitialOfIsEmpty (X := D.V i j)).hom_ext _ _
  cocycle := fun i j k _ _ hjk => by
    haveI := D.F_isOpenImmersion hI hN i j
    haveI := D.isEmpty_pullbackF hq hI i hjk
    exact (LocallyRingedSpace.isInitialOfIsEmpty).hom_ext _ _

/-- The glue datum as a `LocallyRingedSpace.GlueData`. -/
def lrsGlueData (hq : q ∈ I) (hI : I.FG) (hN : 0 < N) : LocallyRingedSpace.GlueData.{u} :=
  { CategoryTheory.GlueData.ofGlueData' (D.glueData' hq hI hN) with
    f_open := by
      haveI hoi : ∀ a b : ULift.{u} ℤ, LocallyRingedSpace.IsOpenImmersion (D.F a b) :=
        D.F_isOpenImmersion hI hN
      rintro i j
      simp only [CategoryTheory.GlueData.ofGlueData', CategoryTheory.GlueData'.f']
      split_ifs with h
      · exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (eqToHom _))
      · exact inferInstanceAs (LocallyRingedSpace.IsOpenImmersion (eqToHom _ ≫ D.F i j)) }

/-- The glue datum as a `FormalScheme.GlueData`: each patch is the affine formal scheme
`Spf A[t]/(t^N - θ_i)` (an adic ring by `rootAlg_isAdicRing`). -/
def formalGlueData (hq : q ∈ I) (hI : I.FG) (hN : 0 < N) [IsNoetherianRing R] :
    FormalScheme.GlueData.{u} where
  toLocallyRingedSpaceGlueData := D.lrsGlueData hq hI hN
  isFormalScheme := fun i => by
    haveI : IsAdicRing (J R I q) := annulus_isAdicRing R I q hI
    letI := rootTopology (J R I q) (D.θ i.down) N
    haveI := rootAlg_isAdicRing (J R I q) (D.θ i.down) N hN
    exact ⟨FormalScheme.Spf (rootIdeal (J R I q) (D.θ i.down) N), ⟨Iso.refl _⟩⟩

/-- **The glued formal root cover along the chain** (a non-affine formal scheme). -/
def rootChainCover (hq : q ∈ I) (hI : I.FG) (hN : 0 < N) [IsNoetherianRing R] :
    FormalScheme.{u} :=
  (D.formalGlueData hq hI hN).gluedFormalScheme

end RootChainData

end Iut.SourceFaithful.GateARootChainGlue
