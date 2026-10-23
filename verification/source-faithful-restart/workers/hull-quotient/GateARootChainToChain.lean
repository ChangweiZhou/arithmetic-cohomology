import GateARootChainCuspCoeff
import FormalSchemes.TateChainInvGlue
import FormalSchemes.GlueMorphisms

/-!
# Gate A3(b): the global structure morphism `rootChainCover ⟶ tateChainInv`

For gluing data `E : ActualRootChainData` over the ACTUAL inversion transition of the Tate chain,
the canonical chart projections `Spf A[t]/(t^N - θ_i) ⟶ Spf A ⟶ tateChainInv` (root structure map
followed by the `i`-th patch inclusion of the original chain) agree on the overlaps, and so glue to
a morphism of locally ringed spaces out of the glued formal root cover:

* `RootChainData.glue_compat`: the overlap obligation of `glueMorphisms` for the root glue datum
  reduces to the forward squares `fX i ≫ k i = tFwd i ≫ fY (i+1) ≫ k (i+1)` (far overlaps are empty,
  backward squares follow by inverting `tFwd`);
* `tateInv_chart_glue`: the original chain's own glue relation
  `annulusOverlapChart ≫ ι_i = transition ≫ annulusOverlapChartY ≫ ι_{i+1}`;
* `chartProj_forward`: the forward squares for `k i = structMap_i ≫ ι_i`, from `overlapRootChartX_over`,
  `overlapRootChartY_over`, `tFwd_over` (which rests on `chainTransitionSpf_eq`) and the chain glue
  relation;
* `ActualRootChainData.toTateChainInv`: **the global structure morphism**;
* `ι_toTateChainInv`: on each patch it is the canonical chart projection;
* `toTateChainInv_unique`: it is the unique morphism with these restrictions;
* the cusp specialization `cuspRootChainToChain` for the actual signed cusp coefficients.

SCOPE: this is the structure morphism of the glued formal root cover of the actual cusp section to
the ORIGINAL inversion-glued chain. It does NOT identify the
cover with EtTh's `R_N`/`Y_N`/`s1`, does not build the second (theta/Kummer) action, all-`N`
coherence, `H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateARootChainToChain

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual

variable {R : Type u} [CommRing R] {I : Ideal R} {q : R} {N : ℕ}

namespace RootChainDataGlue

variable (D : RootChainData R I q N) (hq : q ∈ I) (hI : I.FG) (hN : 0 < N) [IsNoetherianRing R]

/-- **Gluing criterion for morphisms out of the root cover**: only the forward overlap squares
have content. -/
theorem glue_compat {Y : LocallyRingedSpace.{u}} (k : ∀ i : ULift.{u} ℤ, D.U i.down ⟶ Y)
    (hf : ∀ i : ℤ, D.fX i ≫ k ⟨i⟩ = (D.tFwd i).hom ≫ D.fY (i + 1) ≫ k ⟨i + 1⟩)
    (i j : ULift.{u} ℤ) :
    (D.formalGlueData hq hI hN).toLocallyRingedSpaceGlueData.toGlueData.f i j ≫ k i =
      (D.formalGlueData hq hI hN).toLocallyRingedSpaceGlueData.toGlueData.t i j ≫
        (D.formalGlueData hq hI hN).toLocallyRingedSpaceGlueData.toGlueData.f j i ≫ k j := by
  refine CategoryTheory.GlueData.ofGlueData'_f_comp (D.glueData' hq hI hN) k ?_ i j
  intro i j _
  simp only [RootChainData.glueData']
  rcases i with ⟨i⟩
  rcases j with ⟨j⟩
  by_cases h1 : j - i = 1
  · obtain rfl : j = i + 1 := by omega
    rw [D.F_forward (i := ⟨i⟩) (j := ⟨i + 1⟩) h1, RootChainData.T, dif_pos h1,
      D.F_backward (i := ⟨i + 1⟩) (j := ⟨i⟩) (by simp)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [hf i]
  · by_cases h2 : j - i = -1
    · obtain rfl : i = j + 1 := by omega
      rw [D.F_backward (i := ⟨j + 1⟩) (j := ⟨j⟩) h2, RootChainData.T, dif_neg h1, dif_pos h2,
        D.F_forward (i := ⟨j⟩) (j := ⟨j + 1⟩) (by simp)]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [hf j, Iso.inv_hom_id_assoc]
    · haveI : IsEmpty (D.V ⟨i⟩ ⟨j⟩) := (D.V_far h1 h2) ▸ inferInstance
      exact (LocallyRingedSpace.isInitialOfIsEmpty (X := D.V ⟨i⟩ ⟨j⟩)).hom_ext _ _

/-- Gluing morphisms out of the root cover. -/
def glue {Y : LocallyRingedSpace.{u}} (k : ∀ i : ULift.{u} ℤ, D.U i.down ⟶ Y)
    (hf : ∀ i : ℤ, D.fX i ≫ k ⟨i⟩ = (D.tFwd i).hom ≫ D.fY (i + 1) ≫ k ⟨i + 1⟩) :
    (D.rootChainCover hq hI hN).toLocallyRingedSpace ⟶ Y :=
  (D.formalGlueData hq hI hN).glueMorphisms k (glue_compat D hq hI hN k hf)

theorem ι_glue {Y : LocallyRingedSpace.{u}} (k : ∀ i : ULift.{u} ℤ, D.U i.down ⟶ Y)
    (hf : ∀ i : ℤ, D.fX i ≫ k ⟨i⟩ = (D.tFwd i).hom ≫ D.fY (i + 1) ≫ k ⟨i + 1⟩)
    (i : ULift.{u} ℤ) :
    (D.formalGlueData hq hI hN).ι i ≫ glue D hq hI hN k hf = k i :=
  (D.formalGlueData hq hI hN).ι_glueMorphisms k _ i

end RootChainDataGlue

section Chain

variable (R I q) (hq : q ∈ I) (hI : I.FG) [IsNoetherianRing R]

/-- The `i`-th patch inclusion of the ORIGINAL inversion-glued Tate chain. -/
abbrev ιT (i : ULift.{u} ℤ) :
    locallyRingedSpaceObj (annulusIdealOfDefinition R I q) ⟶
      (tateChainInv R I q hq hI).toLocallyRingedSpace :=
  (tateChainInvFormalGlueData R I q hq hI).ι i

/-- **The original chain's glue relation on the forward overlap.** -/
theorem tateInv_chart_glue (i : ℤ) :
    annulusOverlapChart R I q ≫ ιT R I q hq hI ⟨i⟩ =
      (annulusChartTransitionInvSpf R I q hI).hom ≫ annulusOverlapChartY R I q ≫
        ιT R I q hq hI ⟨i + 1⟩ := by
  have hij : (⟨i⟩ : ULift.{u} ℤ) ≠ ⟨i + 1⟩ := fun h => by
    have := congrArg ULift.down h; simp at this
  have key := CategoryTheory.GlueData.ofGlueData'_ι_comp (tateChainInvGlueData' R I q hq hI)
    ⟨i⟩ ⟨i + 1⟩ hij
  have h1 : (⟨i + 1⟩ : ULift.{u} ℤ).down - (⟨i⟩ : ULift.{u} ℤ).down = 1 := by simp
  simp only [tateChainInvGlueData'] at key
  rw [tateF_forward R I q h1, tateTInv_forward R I q hI h1,
    tateF_backward R I q (show (⟨i⟩ : ULift.{u} ℤ).down - (⟨i + 1⟩ : ULift.{u} ℤ).down = -1 by
      simp)] at key
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at key
  exact (cancel_epi _).mp key

end Chain

namespace ActualRootChainData

variable {hI : I.FG} (E : ActualRootChainData R I q hI N) (hq : q ∈ I) (hN : 0 < N)
  [IsNoetherianRing R]

/-- The canonical chart projection of patch `i`: root structure map, then the patch inclusion of the
original chain. -/
abbrev chartProj (i : ULift.{u} ℤ) :
    E.toRootChainData.U i.down ⟶ (tateChainInv R I q hq hI).toLocallyRingedSpace :=
  structMap (J R I q) (E.toRootChainData.θ i.down) N ≫ ιT R I q hq hI i

/-- **Overlap squares of the chart projections.** -/
theorem chartProj_forward (i : ℤ) :
    E.toRootChainData.fX i ≫ chartProj E hq ⟨i⟩ =
      (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) ≫ chartProj E hq ⟨i + 1⟩ := by
  have h1 : E.toRootChainData.fX i ≫ structMap (J R I q) (E.toRootChainData.θ i) N =
      structMap (Jx R I q) (jx R I q (E.toRootChainData.θ i)) N ≫ annulusOverlapChart R I q :=
    overlapRootChartX_over R I q (E.toRootChainData.θ i) N
  have h2 : E.toRootChainData.fY (i + 1) ≫ structMap (J R I q) (E.toRootChainData.θ (i + 1)) N =
      structMap (Jy R I q) (jy R I q (E.toRootChainData.θ (i + 1))) N ≫
        annulusOverlapChartY R I q :=
    overlapRootChartY_over R I q (E.toRootChainData.θ (i + 1)) N
  have h3 : (E.toRootChainData.tFwd i).hom ≫
        structMap (Jy R I q) (jy R I q (E.toRootChainData.θ (i + 1))) N =
      structMap (Jx R I q) (jx R I q (E.toRootChainData.θ i)) N ≫
        (annulusChartTransitionInvSpf R I q hI).hom :=
    GateARootChainActual.ActualRootChainData.tFwd_over R I q hI E i
  have h4 := tateInv_chart_glue R I q hq hI i
  calc E.toRootChainData.fX i ≫ chartProj E hq ⟨i⟩
      = (E.toRootChainData.fX i ≫ structMap (J R I q) (E.toRootChainData.θ i) N) ≫
          ιT R I q hq hI ⟨i⟩ := (Category.assoc _ _ _).symm
    _ = structMap (Jx R I q) (jx R I q (E.toRootChainData.θ i)) N ≫
          (annulusOverlapChart R I q ≫ ιT R I q hq hI ⟨i⟩) := by rw [h1, Category.assoc]
    _ = structMap (Jx R I q) (jx R I q (E.toRootChainData.θ i)) N ≫
          (annulusChartTransitionInvSpf R I q hI).hom ≫ annulusOverlapChartY R I q ≫
            ιT R I q hq hI ⟨i + 1⟩ := by rw [h4]
    _ = ((E.toRootChainData.tFwd i).hom ≫
          structMap (Jy R I q) (jy R I q (E.toRootChainData.θ (i + 1))) N) ≫
            annulusOverlapChartY R I q ≫ ιT R I q hq hI ⟨i + 1⟩ := by
          rw [h3, Category.assoc]
    _ = (E.toRootChainData.tFwd i).hom ≫
          ((E.toRootChainData.fY (i + 1) ≫ structMap (J R I q) (E.toRootChainData.θ (i + 1)) N) ≫
            ιT R I q hq hI ⟨i + 1⟩) := by rw [h2, Category.assoc, Category.assoc]
    _ = (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) ≫
          chartProj E hq ⟨i + 1⟩ := by rw [Category.assoc]

/-- **The global structure morphism** from the glued formal root cover to the ORIGINAL
inversion-glued Tate chain, glued from the canonical chart projections. -/
def toTateChainInv :
    (E.actualRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (tateChainInv R I q hq hI).toLocallyRingedSpace :=
  RootChainDataGlue.glue E.toRootChainData hq hI hN (chartProj E hq) (chartProj_forward E hq)

/-- On each patch, the structure morphism is the canonical chart projection. -/
theorem ι_toTateChainInv (i : ULift.{u} ℤ) :
    (E.toRootChainData.formalGlueData hq hI hN).ι i ≫ toTateChainInv E hq hN =
      structMap (J R I q) (E.toRootChainData.θ i.down) N ≫ ιT R I q hq hI i :=
  RootChainDataGlue.ι_glue _ _ _ _ _ _ i

/-- Uniqueness: the structure morphism is the only morphism restricting to the chart projections. -/
theorem toTateChainInv_unique
    (g : (E.actualRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (tateChainInv R I q hq hI).toLocallyRingedSpace)
    (hg : ∀ i, (E.toRootChainData.formalGlueData hq hI hN).ι i ≫ g =
      structMap (J R I q) (E.toRootChainData.θ i.down) N ≫ ιT R I q hq hI i) :
    g = toTateChainInv E hq hN :=
  (E.toRootChainData.formalGlueData hq hI hN).hom_ext fun i => by
    rw [hg, ι_toTateChainInv]

end ActualRootChainData

section Cusp

open GateARootChainCuspCoeff GateANodeCuspRoot

variable (R I q) (hI : I.FG) [IsNoetherianRing R] (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- **The structure morphism of the actual cusp root cover to the ORIGINAL inversion-glued chain.** -/
def cuspRootChainToChain :
    (cuspRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (tateChainInv R I q hq hI).toLocallyRingedSpace :=
  ActualRootChainData.toTateChainInv (cuspRootChainData R I q hI hq hN) hq hN

/-- On patch `i` it is the root chart `Spf A[t]/(t^N - (-1)^i θ) ⟶ Spf A` followed by the `i`-th
patch inclusion of the chain. -/
theorem ι_cuspRootChainToChain (i : ULift.{u} ℤ) :
    ((cuspRootChainData R I q hI hq hN).toRootChainData.formalGlueData hq hI hN).ι i ≫
        cuspRootChainToChain R I q hI hq hN =
      structMap (J R I q) (nodeCoeff R I q hq hN i.down) N ≫ ιT R I q hq hI i :=
  ActualRootChainData.ι_toTateChainInv (cuspRootChainData R I q hI hq hN) hq hN i

end Cusp

end Iut.SourceFaithful.GateARootChainToChain

#print axioms Iut.SourceFaithful.GateARootChainToChain.ActualRootChainData.toTateChainInv
#print axioms Iut.SourceFaithful.GateARootChainToChain.ActualRootChainData.ι_toTateChainInv
#print axioms Iut.SourceFaithful.GateARootChainToChain.cuspRootChainToChain
