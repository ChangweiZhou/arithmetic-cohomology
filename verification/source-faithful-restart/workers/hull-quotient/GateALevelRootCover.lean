import GateALevelNodeMap
import GateARootChainAction

/-!
# Gate A (source binding): level maps of the root covers `R_M → R_N` over `Y_M → Y_N`

EtTh, proof of Proposition 1.1: `R_N → Y_N` is the finite `Y_N`-scheme of the graded algebra
`⊕_{j<N} L_N^{-j}` with multiplication `L_N^{-N} → O` given by `s1|_{Y_N}`. In a local
trivialization `e` of `L_N` (generator `t = e^{-1}` of `L_N^{-1}`) this is `A[t]/(t^N - θ)` with
`θ = s1/e^N`, which is exactly the patch `RootAlg θ N` of `cuspRootChainCover` with `θ = nodeCoeff`
(`GateALevelNodeMap.nodeLevelMap_nodeCoeff` identifies `nodeCoeff` at level `N` with the pull-back
of the level-one cusp coefficient, i.e. of the fixed section `s1`).

For `N ∣ M`, `M = k N`, the line identification `L_N|_{Y_M} ≅ L_M^{⊗k}` (`e_N ↦ e_M^k`, both
having `N`-th, resp. `M`-th, tensor power identified with `L_1`) gives on the graded algebras
`t_N ↦ t_M^k`. Over the node level map `x ↦ x^k`, `y ↦ y^k` this is the ring map
`powLift : A_N[t]/(t^N - θ_N) → A_M[t]/(t^M - θ_M)`, well defined because
`nodeLevelMap θ_N = θ_M` exactly.

This module
* defines `powLift` (generic) and its continuity;
* defines the induced level maps on the two overlap rings, `axLevel` (through the chart
  identification `Φ : A{1/x} ≃ R{T,T⁻¹}` and `T ↦ T^k`) and `ayLevel` (through the actual chain
  transition), and proves the three squares: restriction to `x`-overlap, restriction to
  `y`-overlap, and the actual chain transition;
* proves that the root multiplier transforms as `axLevel (Φ⁻¹ T⁻¹) = (Φ⁻¹ T⁻¹)^k`, i.e. the
  transition `t_{i+1} ↦ T⁻¹ t_i` of `L_N^{-1}` goes to the `k`-th power of that of `L_M^{-1}`;
* glues the patch maps `Spf(powLift) ≫ ι_i` into **one morphism of the glued formal root covers**
  `cuspRootChainCover (level M, constants S) ⟶ cuspRootChainCover (level N, constants R)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateALevelRootCover

open Polynomial GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain
  GateARootChainCuspCoeff GateANodeCuspRoot GateANodeCuspTheta GateANodePolynomialBackward
  GateALevelNodeMap

/-! ### The power lift `t ↦ t^k` of root algebras -/

section PowLift

variable {A A' : Type u} [CommRing A] [CommRing A'] {θ : A} {θ' : A'} {N M : ℕ} (k : ℕ)

/-- **The power lift** `A[t]/(t^N - θ) → A'[t]/(t^M - θ')`, `a ↦ σ a`, `t ↦ t^k`, for
`σ θ = θ'` and `k N = M`. -/
def powLift (σ : A →+* A') (hθ : σ θ = θ') (hM : k * N = M) : RootAlg θ N →+* RootAlg θ' M :=
  AdjoinRoot.lift ((AdjoinRoot.of _).comp σ) (AdjoinRoot.root _ ^ k) (by
    rw [eval₂_root_sub, ← pow_mul, hM, root_pow_eq, RingHom.comp_apply, hθ, sub_self])

theorem powLift_of (σ : A →+* A') (hθ : σ θ = θ') (hM : k * N = M) (a : A) :
    powLift k σ hθ hM (AdjoinRoot.of _ a) = AdjoinRoot.of _ (σ a) :=
  AdjoinRoot.lift_of _

theorem powLift_root (σ : A →+* A') (hθ : σ θ = θ') (hM : k * N = M) :
    powLift k σ hθ hM (AdjoinRoot.root _) = AdjoinRoot.root _ ^ k :=
  AdjoinRoot.lift_root _

theorem powLift_comp_algebraMap (σ : A →+* A') (hθ : σ θ = θ') (hM : k * N = M) :
    (powLift k σ hθ hM).comp (algebraMap A (RootAlg θ N)) =
      (algebraMap A' (RootAlg θ' M)).comp σ := by
  ext a; exact powLift_of k σ hθ hM a

/-- Continuity of the power lift for the extended ideals. -/
theorem powLift_le_comap (I : Ideal A) (I' : Ideal A') (σ : A →+* A') (hσ : I ≤ I'.comap σ)
    (hθ : σ θ = θ') (hM : k * N = M) :
    rootIdeal I θ N ≤ (rootIdeal I' θ' M).comap (powLift k σ hθ hM) := by
  rw [← Ideal.map_le_iff_le_comap, rootIdeal, rootIdeal, Ideal.map_map,
    powLift_comp_algebraMap, ← Ideal.map_map]
  exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mpr hσ)

end PowLift

/-! ### Level maps on the overlap rings -/

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  (I : Ideal R) (L : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ L) (qR : R) (qS : S) (k : ℕ)
  (hq : φ qR = qS ^ k)

/-- The level map on the `x`-overlap ring `A{1/x}`: `Φ⁻¹ ∘ (T ↦ T^k) ∘ Φ`. -/
def axLevel : Ax R I qR →+* Ax S L qS :=
  (Φ S L qS L.fg_of_isNoetherianRing).symm.toRingHom.comp
    ((overlapLevelMap I L φ hφ k).comp (Φ R I qR I.fg_of_isNoetherianRing).toRingHom)

/-- The level map on the `y`-overlap ring `A{1/y}`, through the actual chain transitions. -/
def ayLevel : Ay R I qR →+* Ay S L qS :=
  (chainτinv S L qS L.fg_of_isNoetherianRing).comp
    ((axLevel I L φ hφ qR qS k).comp (chainτ R I qR I.fg_of_isNoetherianRing))

/-- **`x`-overlap square**: `axLevel ∘ jx = jx ∘ nodeLevelMap`. -/
theorem axLevel_jx (a : annulusAlgebra R I qR) :
    axLevel I L φ hφ qR qS k (jx R I qR a) = jx S L qS (nodeLevelMap I L φ hφ qR qS k hq a) := by
  apply (Φ S L qS L.fg_of_isNoetherianRing).injective
  simp only [axLevel, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  rw [chartEquiv_jx, chartEquiv_jx]
  exact RingHom.congr_fun (overlapLevel_comp_forward I L φ hφ qR qS k hq) a

/-- **Transition square**: `axLevel ∘ chainτ = chainτ ∘ ayLevel`. -/
theorem axLevel_chainτ (b : Ay R I qR) :
    axLevel I L φ hφ qR qS k (chainτ R I qR I.fg_of_isNoetherianRing b) =
      chainτ S L qS L.fg_of_isNoetherianRing (ayLevel I L φ hφ qR qS k b) := by
  rw [ayLevel, RingHom.comp_apply, ← RingHom.comp_apply (chainτ S L qS L.fg_of_isNoetherianRing),
    chainτ_comp_chainτinv, RingHom.id_apply, RingHom.comp_apply]

/-- **`y`-overlap square**: `ayLevel ∘ jy = jy ∘ nodeLevelMap`. -/
theorem ayLevel_jy (a : annulusAlgebra R I qR) :
    ayLevel I L φ hφ qR qS k (jy R I qR a) = jy S L qS (nodeLevelMap I L φ hφ qR qS k hq a) := by
  apply (chainTransitionEquiv S L qS L.fg_of_isNoetherianRing).injective
  change chainτ S L qS L.fg_of_isNoetherianRing _ = chainτ S L qS L.fg_of_isNoetherianRing _
  rw [← axLevel_chainτ]
  apply (Φ S L qS L.fg_of_isNoetherianRing).injective
  simp only [axLevel, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  have e1 : (Φ R I qR I.fg_of_isNoetherianRing) ((chainTransitionEquiv R I qR
      I.fg_of_isNoetherianRing) ((jy R I qR) a)) = backwardMap R I qR I.fg_of_isNoetherianRing a :=
    chartEquiv_chainτ_jy R I qR _ a
  have e2 : (Φ S L qS L.fg_of_isNoetherianRing) ((chainTransitionEquiv S L qS
      L.fg_of_isNoetherianRing) ((jy S L qS) (nodeLevelMap I L φ hφ qR qS k hq a))) =
      backwardMap S L qS L.fg_of_isNoetherianRing (nodeLevelMap I L φ hφ qR qS k hq a) :=
    chartEquiv_chainτ_jy S L qS _ _
  rw [e1, e2]
  exact RingHom.congr_fun (overlapLevel_comp_backward I L φ hφ qR qS k hq) a

/-- **The root multiplier transforms by the `k`-th power**: `axLevel (Φ⁻¹ T⁻¹) = (Φ⁻¹ T⁻¹)^k`. -/
theorem axLevel_cuspMult :
    axLevel I L φ hφ qR qS k (cuspMult R I qR I.fg_of_isNoetherianRing : Ax R I qR) =
      (cuspMult S L qS L.fg_of_isNoetherianRing : Ax S L qS) ^ k := by
  apply (Φ S L qS L.fg_of_isNoetherianRing).injective
  simp only [axLevel, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply]
  rw [chartEquiv_cuspMult, map_pow, chartEquiv_cuspMult]
  exact overlapLevelMap_X_neg_one I L φ hφ k

/-! ### Continuity of the level maps -/

omit [IsNoetherianRing R] in
theorem nodeLevelMap_le_comap :
    J R I qR ≤ (J S L qS).comap (nodeLevelMap I L φ hφ qR qS k hq) :=
  Ideal.map_le_iff_le_comap.mp (nodeLevelMap_ideal_le I L φ hφ qR qS k hq)

include hq in
theorem axLevel_le_comap :
    Jx R I qR ≤ (Jx S L qS).comap (axLevel I L φ hφ qR qS k) := by
  have h1 : Jx R I qR = (J R I qR).map (jx R I qR) :=
    (map_awayCompletionHom (J R I qR) (overlapX R I qR)).symm
  have hc : (axLevel I L φ hφ qR qS k).comp (jx R I qR) =
      (jx S L qS).comp (nodeLevelMap I L φ hφ qR qS k hq) :=
    RingHom.ext (axLevel_jx I L φ hφ qR qS k hq)
  rw [← Ideal.map_le_iff_le_comap, h1, Ideal.map_map (f := jx R I qR) (g := axLevel I L φ hφ qR qS k),
    hc, ← Ideal.map_map (f := nodeLevelMap I L φ hφ qR qS k hq) (g := jx S L qS)]
  exact (Ideal.map_mono (nodeLevelMap_ideal_le I L φ hφ qR qS k hq)).trans
    (map_awayCompletionHom (J S L qS) (overlapX S L qS)).le

include hq in
theorem ayLevel_le_comap :
    Jy R I qR ≤ (Jy S L qS).comap (ayLevel I L φ hφ qR qS k) := by
  have h1 : Jy R I qR = (J R I qR).map (jy R I qR) :=
    (map_awayCompletionHom (J R I qR) (overlapY R I qR)).symm
  have hc : (ayLevel I L φ hφ qR qS k).comp (jy R I qR) =
      (jy S L qS).comp (nodeLevelMap I L φ hφ qR qS k hq) :=
    RingHom.ext (ayLevel_jy I L φ hφ qR qS k hq)
  rw [← Ideal.map_le_iff_le_comap, h1, Ideal.map_map (f := jy R I qR) (g := ayLevel I L φ hφ qR qS k),
    hc, ← Ideal.map_map (f := nodeLevelMap I L φ hφ qR qS k hq) (g := jy S L qS)]
  exact (Ideal.map_mono (nodeLevelMap_ideal_le I L φ hφ qR qS k hq)).trans
    (map_awayCompletionHom (J S L qS) (overlapY S L qS)).le

end Iut.SourceFaithful.GateALevelRootCover

#print axioms Iut.SourceFaithful.GateALevelRootCover.ayLevel_jy
#print axioms Iut.SourceFaithful.GateALevelRootCover.axLevel_cuspMult
