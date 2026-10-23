import GateALevelRootChainMap

/-!
# Gate A (source binding): coherence of the level maps — one system over all `N`

The level maps of `GateALevelRootChainMap` are functorial:
* `nodeLevelMap_comp`, `nodeLevelMap_id`: the node power maps compose (`x ↦ x^{k₁} ↦ x^{k₂ k₁}`)
  and the trivial level map is the identity;
* `powLift_comp`, `powLift_id`: the same for the root lifts `t ↦ t^k`;
* `patchLevel_comp`, `patchLevel_id`: hence for the patch maps;
* `levelMap_comp`, `levelMap_id`: hence for the glued level morphisms of root covers.

Consequently any coherent tower of constants (`ConstTower`: rings `R_n`, ideals, node parameters
`q_n`, maps `R_n → R_m` for `n ∣ m` with `q_n ↦ q_m^{m/n}`, functorial) gives ONE coherent system
of cusp root covers `towerCover n` with transition morphisms `towerMap` for `n ∣ m`, satisfying
`towerMap_refl` and `towerMap_trans`. A canonical tower over any `(R, I, q)` is constructed in
`GateALevelTower`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum RestrictedLaurentSeries

universe u

namespace Iut.SourceFaithful.GateALevelRootCover

open Polynomial GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain
  GateARootChainCuspCoeff GateANodeCuspRoot GateANodeCuspTheta GateANodePolynomialBackward
  GateALevelNodeMap GateARootChainAction GateACuspThetaLimit

/-! ### Functoriality of the power lift -/

section PowLiftFunctor

variable {A A' A'' : Type u} [CommRing A] [CommRing A'] [CommRing A''] {θ : A} {θ' : A'}
  {θ'' : A''} {N M P : ℕ}

theorem powLift_congr {k : ℕ} {σ₁ σ₂ : A →+* A'} (hσ : σ₁ = σ₂) (h₁ : σ₁ θ = θ') (h₂ : σ₂ θ = θ')
    (hM : k * N = M) : powLift k σ₁ h₁ hM = powLift k σ₂ h₂ hM := by
  subst hσ; rfl

theorem powLift_comp (k₁ k₂ : ℕ) (σ₁ : A →+* A') (σ₂ : A' →+* A'') (h₁ : σ₁ θ = θ')
    (h₂ : σ₂ θ' = θ'') (hM : k₁ * N = M) (hP : k₂ * M = P) :
    (powLift (θ := θ') (N := M) k₂ σ₂ h₂ hP).comp (powLift k₁ σ₁ h₁ hM) =
      powLift (k₂ * k₁) (σ₂.comp σ₁) (by rw [RingHom.comp_apply, h₁, h₂])
        (by rw [← hP, ← hM, mul_assoc]) := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, powLift_of]
  · simp only [RingHom.comp_apply, powLift_root, map_pow, ← pow_mul]

theorem powLift_id (hN : 1 * N = N) :
    powLift (θ := θ) 1 (RingHom.id A) rfl hN = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, powLift_of, RingHom.id_apply]
  · simp only [powLift_root, pow_one, RingHom.id_apply]

end PowLiftFunctor

/-! ### Functoriality of the node level maps -/

section NodeFunctor

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [IsNoetherianRing R]
  [IsNoetherianRing S] [IsNoetherianRing T]

local instance nodeCompleteGen {A : Type u} [CommRing A] [IsNoetherianRing A] (K : Ideal A)
    (q : A) : IsAdicComplete (annulusIdealOfDefinition A K q) (annulusAlgebra A K q) :=
  (annulus_isAdicRing A K q K.fg_of_isNoetherianRing).toIsAdicComplete

/-- Two ring maps from the node ring into a node ring over the same constant map, agreeing on `x`
and `y`, are equal. -/
theorem node_hom_ext_node (I : Ideal R) (K : Ideal T) (χ : R →+* T) (hχ : I.map χ ≤ K) (qR : R)
    (qT : T) {F G : annulusAlgebra R I qR →+* annulusAlgebra T K qT}
    (hF : ∀ r : R, F (algebraMap R _ r) = algebraMap T _ (χ r))
    (hG : ∀ r : R, G (algebraMap R _ r) = algebraMap T _ (χ r))
    (hx : F (overlapX R I qR) = G (overlapX R I qR))
    (hy : F (overlapY R I qR) = G (overlapY R I qR)) : F = G := by
  apply Ideal.Quotient.ringHom_ext
  have hF' : ∀ r : R, (F.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap T _ (χ r) := fun r => by
    rw [RingHom.comp_apply, ← hF r]; rfl
  have hG' : ∀ r : R, (G.comp (Ideal.Quotient.mk _)) (algebraMap R (annulusRing R I) r) =
      algebraMap T _ (χ r) := fun r => by
    rw [RingHom.comp_apply, ← hG r]; rfl
  have cont : ∀ (H : annulusRing R I →+* annulusAlgebra T K qT),
      (∀ r : R, H (algebraMap R (annulusRing R I) r) = algebraMap T _ (χ r)) →
      ∀ (m : ℕ) (a : annulusRing R I), a ∈ RestrictedPowerSeries.idealOfDefinition R I 2 ^ m →
        H a ∈ annulusIdealOfDefinition T K qT ^ m := by
    intro H hH m a ha
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map] at ha
    rw [annulusIdealOfDefinition_eq]
    exact map_pow_mem _ _ H (map_extension_le I K χ hχ H hH) ha
  refine RestrictedPowerSeries.hom_ext (annulusIdealOfDefinition T K qT)
    I.fg_of_isNoetherianRing (cont _ hF') (cont _ hG') (fun r => by rw [hF' r, hG' r]) ?_
  intro i
  fin_cases i
  · exact hx
  · exact hy

variable (I : Ideal R) (L : Ideal S) (K : Ideal T) (φ : R →+* S) (ψ : S →+* T)
  (hφ : I.map φ ≤ L) (hψ : L.map ψ ≤ K) (qR : R) (qS : S) (qT : T) (k₁ k₂ : ℕ)
  (hq₁ : φ qR = qS ^ k₁) (hq₂ : ψ qS = qT ^ k₂)

omit [IsNoetherianRing R] [IsNoetherianRing S] [IsNoetherianRing T] in
include hφ hψ in
theorem comp_le : I.map (ψ.comp φ) ≤ K := by
  rw [← Ideal.map_map]
  exact (Ideal.map_mono hφ).trans hψ

omit [IsNoetherianRing R] [IsNoetherianRing S] [IsNoetherianRing T] in
include hq₁ hq₂ in
theorem comp_q : (ψ.comp φ) qR = qT ^ (k₂ * k₁) := by
  rw [RingHom.comp_apply, hq₁, map_pow, hq₂, ← pow_mul]

/-- **The node level maps compose**: `(x ↦ x^{k₂}) ∘ (x ↦ x^{k₁}) = (x ↦ x^{k₂ k₁})`. -/
theorem nodeLevelMap_comp :
    (nodeLevelMap L K ψ hψ qS qT k₂ hq₂).comp (nodeLevelMap I L φ hφ qR qS k₁ hq₁) =
      nodeLevelMap I K (ψ.comp φ) (comp_le I L K φ ψ hφ hψ) qR qT (k₂ * k₁)
        (comp_q φ ψ qR qS qT k₁ k₂ hq₁ hq₂) := by
  apply node_hom_ext_node I K (ψ.comp φ) (comp_le I L K φ ψ hφ hψ) qR qT
  · intro r
    rw [RingHom.comp_apply, nodeLevelMap_algebraMap, nodeLevelMap_algebraMap, RingHom.comp_apply]
  · intro r
    rw [nodeLevelMap_algebraMap]
  · rw [RingHom.comp_apply, nodeLevelMap_x, map_pow, nodeLevelMap_x, nodeLevelMap_x, ← pow_mul]
  · rw [RingHom.comp_apply, nodeLevelMap_y, map_pow, nodeLevelMap_y, nodeLevelMap_y, ← pow_mul]

/-- The trivial level map is the identity. -/
theorem nodeLevelMap_id :
    nodeLevelMap I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR 1 (by rw [pow_one]; rfl) =
      RingHom.id _ := by
  apply node_hom_ext_node I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR
  · intro r
    rw [nodeLevelMap_algebraMap]
  · intro r
    rfl
  · rw [nodeLevelMap_x, pow_one]; rfl
  · rw [nodeLevelMap_y, pow_one]; rfl

end NodeFunctor

/-! ### Functoriality of the glued level morphisms -/

section CoverFunctor

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] [IsNoetherianRing R]
  [IsNoetherianRing S] [IsNoetherianRing T]
  {I : Ideal R} {L : Ideal S} {K : Ideal T} (φ : R →+* S) (ψ : S →+* T)
  (hφ : I.map φ ≤ L) (hψ : L.map ψ ≤ K) {qR : R} {qS : S} {qT : T} (k₁ k₂ : ℕ)
  (hq₁ : φ qR = qS ^ k₁) (hq₂ : ψ qS = qT ^ k₂) {N M P : ℕ} (hM : k₁ * N = M) (hP : k₂ * M = P)
  (ER : ActualRootChainData R I qR I.fg_of_isNoetherianRing N)
  (ES : ActualRootChainData S L qS L.fg_of_isNoetherianRing M)
  (ET : ActualRootChainData T K qT K.fg_of_isNoetherianRing P)
  (hθ₁ : ∀ i, nodeLevelMap I L φ hφ qR qS k₁ hq₁ (ER.θ i) = ES.θ i)
  (hθ₂ : ∀ i, nodeLevelMap L K ψ hψ qS qT k₂ hq₂ (ES.θ i) = ET.θ i)

include hM hP in
theorem compM : (k₂ * k₁) * N = P := by rw [← hP, ← hM, mul_assoc]

include hθ₁ hθ₂ in
theorem compθ (i : ℤ) :
    nodeLevelMap I K (ψ.comp φ) (comp_le I L K φ ψ hφ hψ) qR qT (k₂ * k₁)
      (comp_q φ ψ qR qS qT k₁ k₂ hq₁ hq₂) (ER.θ i) = ET.θ i := by
  rw [← nodeLevelMap_comp I L K φ ψ hφ hψ qR qS qT k₁ k₂ hq₁ hq₂, RingHom.comp_apply, hθ₁, hθ₂]

/-- **The patch level maps compose.** -/
theorem patchLevel_comp (i : ℤ) :
    patchLevel ψ hψ k₂ hq₂ hP ES ET hθ₂ i ≫ patchLevel φ hφ k₁ hq₁ hM ER ES hθ₁ i =
      patchLevel (ψ.comp φ) (comp_le I L K φ ψ hφ hψ) (k₂ * k₁)
        (comp_q φ ψ qR qS qT k₁ k₂ hq₁ hq₂) (compM k₁ k₂ hM hP) ER ET
        (compθ φ ψ hφ hψ k₁ k₂ hq₁ hq₂ ER ES ET hθ₁ hθ₂) i := by
  refine (spf_comp_eq _ _ _ _ _ _ _).trans ?_
  apply locallyRingedSpaceMap_congr
  rw [powLift_comp]
  exact powLift_congr (nodeLevelMap_comp I L K φ ψ hφ hψ qR qS qT k₁ k₂ hq₁ hq₂) _ _ _

variable (hqR : qR ∈ I) (hqS : qS ∈ L) (hqT : qT ∈ K) (hN : 0 < N) (hM' : 0 < M) (hP' : 0 < P)
  (hv₁ : ∀ i, axLevel I L φ hφ qR qS k₁ (ER.v i : Ax R I qR) = (ES.v i : Ax S L qS) ^ k₁)
  (hv₂ : ∀ i, axLevel L K ψ hψ qS qT k₂ (ES.v i : Ax S L qS) = (ET.v i : Ax T K qT) ^ k₂)
  (hv₁₂ : ∀ i, axLevel I K (ψ.comp φ) (comp_le I L K φ ψ hφ hψ) qR qT (k₂ * k₁)
    (ER.v i : Ax R I qR) = (ET.v i : Ax T K qT) ^ (k₂ * k₁))

/-- **Coherence of the glued level morphisms**: `R_P ⟶ R_M ⟶ R_N` is the level map `R_P ⟶ R_N`
of the composite constants and the product exponent. -/
theorem levelMap_comp :
    levelMap ψ hψ k₂ hq₂ hP ES ET hθ₂ hv₂ hqS hqT hM' hP' ≫
        levelMap φ hφ k₁ hq₁ hM ER ES hθ₁ hv₁ hqR hqS hN hM' =
      levelMap (ψ.comp φ) (comp_le I L K φ ψ hφ hψ) (k₂ * k₁)
        (comp_q φ ψ qR qS qT k₁ k₂ hq₁ hq₂) (compM k₁ k₂ hM hP) ER ET
        (compθ φ ψ hφ hψ k₁ k₂ hq₁ hq₂ ER ES ET hθ₁ hθ₂) hv₁₂ hqR hqT hN hP' :=
  (ET.toRootChainData.formalGlueData hqT K.fg_of_isNoetherianRing hP').hom_ext
    fun (i : ULift.{u} ℤ) =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ levelMap φ hφ k₁ hq₁ hM ER ES hθ₁ hv₁ hqR hqS hN hM')
        (ι_levelMap ψ hψ k₂ hq₂ hP ES ET hθ₂ hv₂ hqS hqT hM' hP' i)).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchLevel ψ hψ k₂ hq₂ hP ES ET hθ₂ (ULift.down i) ≫ ·)
        (ι_levelMap φ hφ k₁ hq₁ hM ER ES hθ₁ hv₁ hqR hqS hN hM' i)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ιR ER hqR hN i)
        (patchLevel_comp φ ψ hφ hψ k₁ k₂ hq₁ hq₂ hM hP ER ES ET hθ₁ hθ₂ (ULift.down i))).trans
      (ι_levelMap _ _ _ _ _ ER ET _ hv₁₂ hqR hqT hN hP' i).symm)))))

/-- **The trivial level morphism is the identity.** -/
theorem levelMap_id
    (hθ : ∀ i, nodeLevelMap I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR 1
      (by rw [pow_one]; rfl) (ER.θ i) = ER.θ i)
    (hv : ∀ i, axLevel I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR 1 (ER.v i : Ax R I qR) =
      (ER.v i : Ax R I qR) ^ 1) :
    levelMap (RingHom.id R) (by rw [Ideal.map_id]) 1 (by rw [pow_one]; rfl) (one_mul N) ER ER hθ hv
      hqR hqR hN hN = 𝟙 _ :=
  (ER.toRootChainData.formalGlueData hqR I.fg_of_isNoetherianRing hN).hom_ext
    fun (i : ULift.{u} ℤ) => by
    have hp : ∀ j : ℤ, patchLevel (RingHom.id R) (by rw [Ideal.map_id]) 1 (by rw [pow_one]; rfl)
        (one_mul N) ER ER hθ j = 𝟙 _ := fun j => by
      rw [← locallyRingedSpaceMap_id]
      apply locallyRingedSpaceMap_congr
      rw [powLift_congr (nodeLevelMap_id I qR) _ (by rw [RingHom.id_apply]) (one_mul N)]
      exact powLift_id (one_mul N)
    exact (ι_levelMap _ _ _ _ _ ER ER hθ hv hqR hqR hN hN i).trans
      ((congrArg (· ≫ ιR ER hqR hN i) (hp (ULift.down i))).trans
        ((Category.id_comp _).trans (Category.comp_id _).symm))

end CoverFunctor

end Iut.SourceFaithful.GateALevelRootCover

#print axioms Iut.SourceFaithful.GateALevelRootCover.levelMap_comp
#print axioms Iut.SourceFaithful.GateALevelRootCover.levelMap_id
