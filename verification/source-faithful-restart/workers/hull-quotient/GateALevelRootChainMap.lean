import GateALevelRootCover

/-!
# Gate A (source binding): the glued level morphism of cusp root covers `R_M ⟶ R_N`

For constants `φ : R → S` (`φ(I) ⊆ L`, `φ(q_R) = q_S^k`) and `k N = M`, consider root-chain data
`E_R` (level `N`, over `R`) and `E_S` (level `M`, over `S`) on the ACTUAL inversion transition,
whose coefficients and multipliers correspond under the level maps:
`nodeLevelMap θ^R_i = θ^S_i` and `axLevel v^R_i = (v^S_i)^k`. Then the patch maps
`Spf(powLift) : Spf A_S[t]/(t^M - θ^S_i) ⟶ Spf A_R[t]/(t^N - θ^R_i)` (`t_N ↦ t_M^k` over
`x ↦ x^k`, `y ↦ y^k`), followed by the patch inclusions of the level-`N` cover, agree on the
overlaps and glue to `levelMap`, a morphism of glued formal root covers.

For the actual cusp data (`nodeCoeff`, multipliers `Φ⁻¹(T⁻¹)`) both correspondences are PROVED
(`coeff_level`, `axLevel_cuspMult`), giving `cuspLevelMap`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateALevelRootCover

open Polynomial GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain
  GateARootChainCuspCoeff GateANodeCuspRoot GateANodeCuspTheta GateANodePolynomialBackward
  GateALevelNodeMap GateARootChainAction

theorem tFwd_hom_eq {A : Type u} [CommRing A] {I₀ : Ideal A} {q₀ : A} {N₀ : ℕ}
    (D : RootChainData A I₀ q₀ N₀) (i : ℤ) :
    (D.tFwd i).hom = formalBaseLift (Jy A I₀ q₀) (Jx A I₀ q₀) D.τ D.adic (D.v i : Ax A I₀ q₀)
      (D.coeff i) := rfl

theorem one_pow_mul_self {A : Type u} [CommRing A] (θ : A) (n : ℕ) : θ = 1 ^ n * θ := by
  rw [one_pow, one_mul]

variable {R S : Type u} [CommRing R] [CommRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  (I : Ideal R) (L : Ideal S) (φ : R →+* S) (hφ : I.map φ ≤ L) (qR : R) (qS : S) (k : ℕ)
  (hq : φ qR = qS ^ k) {N M : ℕ} (hkN : k * N = M)

section Generic

variable {I L qR qS}
variable (ER : ActualRootChainData R I qR I.fg_of_isNoetherianRing N)
  (ES : ActualRootChainData S L qS L.fg_of_isNoetherianRing M)
  (hθ : ∀ i, nodeLevelMap I L φ hφ qR qS k hq (ER.θ i) = ES.θ i)
  (hv : ∀ i, axLevel I L φ hφ qR qS k (ER.v i : Ax R I qR) = (ES.v i : Ax S L qS) ^ k)

include hθ in
theorem level_x (i : ℤ) :
    axLevel I L φ hφ qR qS k (jx R I qR (ER.θ i)) = jx S L qS (ES.θ i) := by
  rw [axLevel_jx I L φ hφ qR qS k hq, hθ]

include hθ in
theorem level_y (i : ℤ) :
    ayLevel I L φ hφ qR qS k (jy R I qR (ER.θ i)) = jy S L qS (ES.θ i) := by
  rw [ayLevel_jy I L φ hφ qR qS k hq, hθ]

/-- The patch level map `Spf A_S[t]/(t^M - θ^S_i) ⟶ Spf A_R[t]/(t^N - θ^R_i)`. -/
abbrev patchLevel (i : ℤ) : ES.toRootChainData.U i ⟶ ER.toRootChainData.U i :=
  locallyRingedSpaceMap (rootIdeal (J R I qR) (ER.θ i) N) (rootIdeal (J S L qS) (ES.θ i) M)
    (powLift k (nodeLevelMap I L φ hφ qR qS k hq) (hθ i) hkN)
    (powLift_le_comap k _ _ _ (nodeLevelMap_le_comap I L φ hφ qR qS k hq) _ hkN)

/-- The level map of the `x`-overlap root charts. -/
abbrev vxLevel (i : ℤ) : ES.toRootChainData.Vx i ⟶ ER.toRootChainData.Vx i :=
  locallyRingedSpaceMap (rootIdeal (Jx R I qR) (jx R I qR (ER.θ i)) N)
    (rootIdeal (Jx S L qS) (jx S L qS (ES.θ i)) M)
    (powLift k (axLevel I L φ hφ qR qS k) (level_x φ hφ k hq ER ES hθ i) hkN)
    (powLift_le_comap k _ _ _ (axLevel_le_comap I L φ hφ qR qS k hq) _ hkN)

/-- The level map of the `y`-overlap root charts. -/
abbrev vyLevel (i : ℤ) : ES.toRootChainData.Vy i ⟶ ER.toRootChainData.Vy i :=
  locallyRingedSpaceMap (rootIdeal (Jy R I qR) (jy R I qR (ER.θ i)) N)
    (rootIdeal (Jy S L qS) (jy S L qS (ES.θ i)) M)
    (powLift k (ayLevel I L φ hφ qR qS k) (level_y φ hφ k hq ER ES hθ i) hkN)
    (powLift_le_comap k _ _ _ (ayLevel_le_comap I L φ hφ qR qS k hq) _ hkN)

theorem ring_fX (i : ℤ) :
    (baseLift (jx S L qS) 1 (one_pow_mul_self (jx S L qS (ES.θ i)) M)).comp
        (powLift k (nodeLevelMap I L φ hφ qR qS k hq) (hθ i) hkN) =
      (powLift k (axLevel I L φ hφ qR qS k) (level_x φ hφ k hq ER ES hθ i) hkN).comp
        (baseLift (jx R I qR) 1 (one_pow_mul_self (jx R I qR (ER.θ i)) N)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of, powLift_of]
    rw [axLevel_jx I L φ hφ qR qS k hq]
  · simp only [RingHom.comp_apply, baseLift_root, powLift_root, map_pow, map_one,
      one_mul]

theorem ring_fY (i : ℤ) :
    (baseLift (jy S L qS) 1 (one_pow_mul_self (jy S L qS (ES.θ i)) M)).comp
        (powLift k (nodeLevelMap I L φ hφ qR qS k hq) (hθ i) hkN) =
      (powLift k (ayLevel I L φ hφ qR qS k) (level_y φ hφ k hq ER ES hθ i) hkN).comp
        (baseLift (jy R I qR) 1 (one_pow_mul_self (jy R I qR (ER.θ i)) N)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of, powLift_of]
    rw [ayLevel_jy I L φ hφ qR qS k hq]
  · simp only [RingHom.comp_apply, baseLift_root, powLift_root, map_pow, map_one,
      one_mul]

include hv in
theorem ring_tFwd (i : ℤ) :
    (baseLift (chainτ S L qS L.fg_of_isNoetherianRing) (ES.v i : Ax S L qS) (ES.coeff i)).comp
        (powLift k (ayLevel I L φ hφ qR qS k) (level_y φ hφ k hq ER ES hθ (i + 1)) hkN) =
      (powLift k (axLevel I L φ hφ qR qS k) (level_x φ hφ k hq ER ES hθ i) hkN).comp
        (baseLift (chainτ R I qR I.fg_of_isNoetherianRing) (ER.v i : Ax R I qR) (ER.coeff i)) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, baseLift_of, powLift_of]
    rw [axLevel_chainτ I L φ hφ qR qS k a]
  · simp only [RingHom.comp_apply, baseLift_root, powLift_root, map_pow, map_mul, powLift_of,
      mul_pow]
    congr 1
    exact (map_pow _ _ _).symm.trans (congrArg (AdjoinRoot.of _) (hv i).symm)

/-- **`x`-overlap square** of the patch level maps. -/
theorem fX_level (i : ℤ) :
    ES.toRootChainData.fX i ≫ patchLevel φ hφ k hq hkN ER ES hθ i =
      vxLevel φ hφ k hq hkN ER ES hθ i ≫ ER.toRootChainData.fX i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_fX φ hφ k hq hkN ER ES hθ i)

/-- **`y`-overlap square** of the patch level maps. -/
theorem fY_level (i : ℤ) :
    ES.toRootChainData.fY i ≫ patchLevel φ hφ k hq hkN ER ES hθ i =
      vyLevel φ hφ k hq hkN ER ES hθ i ≫ ER.toRootChainData.fY i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_fY φ hφ k hq hkN ER ES hθ i)

include hv in
/-- **Transition square**: the level maps intertwine the actual root transitions. -/
theorem tFwd_level (i : ℤ) :
    (ES.toRootChainData.tFwd i).hom ≫ vyLevel φ hφ k hq hkN ER ES hθ (i + 1) =
      vxLevel φ hφ k hq hkN ER ES hθ i ≫ (ER.toRootChainData.tFwd i).hom := by
  rw [tFwd_hom_eq, tFwd_hom_eq]
  refine (spf_comp_eq _ _ _ _ _ _ _).trans (Eq.trans ?_ (spf_comp_eq _ _ _ _ _ _ _).symm)
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (ring_tFwd φ hφ k hq hkN ER ES hθ hv i)

variable (hqR : qR ∈ I) (hqS : qS ∈ L) (hN : 0 < N) (hM : 0 < M)

/-- The glued target patch inclusion of the level-`N` cover. -/
abbrev ιR (i : ULift.{u} ℤ) :=
  (ER.toRootChainData.formalGlueData hqR I.fg_of_isNoetherianRing hN).ι i

include hv in
/-- **The patch level maps agree on the overlaps.** -/
theorem patchLevel_forward (i : ℤ) :
    ES.toRootChainData.fX i ≫ patchLevel φ hφ k hq hkN ER ES hθ i ≫ ιR ER hqR hN ⟨i⟩ =
      (ES.toRootChainData.tFwd i).hom ≫ ES.toRootChainData.fY (i + 1) ≫
        patchLevel φ hφ k hq hkN ER ES hθ (i + 1) ≫ ιR ER hqR hN ⟨i + 1⟩ := by
  rw [← Category.assoc, fX_level, Category.assoc,
    RootChainDataGlueRel.rootChain_glue_rel ER.toRootChainData hqR I.fg_of_isNoetherianRing hN i,
    ← Category.assoc (ES.toRootChainData.fY (i + 1)), fY_level, ← Category.assoc,
    ← Category.assoc, ← tFwd_level φ hφ k hq hkN ER ES hθ hv]
  simp only [Category.assoc]

/-- **The level morphism of glued formal root covers** `R_M ⟶ R_N` (generic form). -/
def levelMap :
    (ES.actualRootChainCover S L qS L.fg_of_isNoetherianRing hqS hM).toLocallyRingedSpace ⟶
      (ER.actualRootChainCover R I qR I.fg_of_isNoetherianRing hqR hN).toLocallyRingedSpace :=
  RootChainDataGlue.glue ES.toRootChainData hqS L.fg_of_isNoetherianRing hM
    (fun i => patchLevel φ hφ k hq hkN ER ES hθ i.down ≫ ιR ER hqR hN i)
    (patchLevel_forward φ hφ k hq hkN ER ES hθ hv hqR hN)

/-- On each patch, the level morphism is `Spf(powLift)` followed by the patch inclusion. -/
theorem ι_levelMap (i : ULift.{u} ℤ) :
    (ES.toRootChainData.formalGlueData hqS L.fg_of_isNoetherianRing hM).ι i ≫
        levelMap φ hφ k hq hkN ER ES hθ hv hqR hqS hN hM =
      patchLevel φ hφ k hq hkN ER ES hθ i.down ≫ ιR ER hqR hN i :=
  RootChainDataGlue.ι_glue _ _ _ _ _ _ i

end Generic

/-! ### The actual cusp root covers -/

section Cusp

variable (hqR : qR ∈ I) (hqS : qS ∈ L) (hN : 0 < N) (hM : 0 < M)

include hkN in
/-- The level-`N` cusp coefficients pull back exactly to the level-`M` ones. -/
theorem coeff_level (i : ℤ) :
    nodeLevelMap I L φ hφ qR qS k hq (nodeCoeff R I qR hqR hN i) = nodeCoeff S L qS hqS hM i := by
  subst hkN
  exact nodeLevelMap_nodeCoeff I L φ hφ qR qS k hq hqR hqS hN hM i

omit [IsNoetherianRing S] in
/-- Kernel-friendly unfolding of the cusp multipliers. -/
theorem cusp_v_eq (i : ℤ) :
    ((cuspRootChainData R I qR I.fg_of_isNoetherianRing hqR hN).v i : Ax R I qR) =
      cuspMult R I qR I.fg_of_isNoetherianRing := by
  rw [cuspRootChainData]
  rfl

omit [IsNoetherianRing S] in
/-- Kernel-friendly unfolding of the cusp coefficients. -/
theorem cusp_θ_eq (i : ℤ) :
    (cuspRootChainData R I qR I.fg_of_isNoetherianRing hqR hN).θ i = nodeCoeff R I qR hqR hN i := by
  rw [cuspRootChainData]

theorem cuspMult_level (i : ℤ) :
    axLevel I L φ hφ qR qS k
        ((cuspRootChainData R I qR I.fg_of_isNoetherianRing hqR hN).v i : Ax R I qR) =
      ((cuspRootChainData S L qS L.fg_of_isNoetherianRing hqS hM).v i : Ax S L qS) ^ k := by
  rw [cusp_v_eq, cusp_v_eq]
  exact axLevel_cuspMult I L φ hφ qR qS k

include hkN in
theorem cuspCoeff_level (i : ℤ) :
    nodeLevelMap I L φ hφ qR qS k hq ((cuspRootChainData R I qR I.fg_of_isNoetherianRing hqR hN).θ i) =
      (cuspRootChainData S L qS L.fg_of_isNoetherianRing hqS hM).θ i := by
  rw [cusp_θ_eq, cusp_θ_eq]
  exact coeff_level I L φ hφ qR qS k hq hkN hqR hqS hN hM i

/-- **The level morphism of the actual cusp root covers** `R_M ⟶ R_N`, over the power maps
`t_N ↦ t_M^k`, `x ↦ x^k`, `y ↦ y^k`, `q_N ↦ q_M^k` and the constant map `φ`. -/
def cuspLevelMap :
    (cuspRootChainCover S L qS L.fg_of_isNoetherianRing hqS hM).toLocallyRingedSpace ⟶
      (cuspRootChainCover R I qR I.fg_of_isNoetherianRing hqR hN).toLocallyRingedSpace :=
  levelMap φ hφ k hq hkN (cuspRootChainData R I qR I.fg_of_isNoetherianRing hqR hN)
    (cuspRootChainData S L qS L.fg_of_isNoetherianRing hqS hM)
    (cuspCoeff_level I L φ hφ qR qS k hq hkN hqR hqS hN hM)
    (cuspMult_level I L φ hφ qR qS k hqR hqS hN hM) hqR hqS hN hM

end Cusp

end Iut.SourceFaithful.GateALevelRootCover

#print axioms Iut.SourceFaithful.GateALevelRootCover.levelMap
#print axioms Iut.SourceFaithful.GateALevelRootCover.ι_levelMap
#print axioms Iut.SourceFaithful.GateALevelRootCover.cuspLevelMap
