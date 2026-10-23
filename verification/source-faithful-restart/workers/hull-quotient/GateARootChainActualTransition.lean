import GateARootChainGlue
import FormalSchemes.TateChainStructMapInv

/-!
# Gate A3(b): the glued formal root cover over the ACTUAL inversion transition of the chain

`GateARootChainGlue` glues formal root charts along the Tate annulus chain from an abstract
ring-level overlap transition `τ`. Here `τ` is fixed to be the chain's own transition:

* `chainTransitionEquiv`: the ring isomorphism `A{1/y} ≃+* A{1/x}` obtained by composing the two
  completion transports with the inverse completed `𝔾m`-inversion `annulusOverlapInversion`
  (`chainTransitionEquiv_toRingHom` gives it as the explicit composite);
* `chainτ_isAdicHom`, `chainτinv_isAdicHom`: it is adic in both directions;
* `chainTransitionSpf_eq`: **its formal spectrum is the vendored chain transition**
  `(annulusChartTransitionInvSpf R I q hI).hom`, the same transition by which `tateChainInv` is
  glued;
* `ActualRootChainData`: gluing data whose transition is this actual one. Only the node
  coefficients `θ_i`, the multipliers `v_i` and the coefficient law remain as inputs.
  `toRootChainData` and `actualRootChainCover` give the glued formal root cover;
* `tFwd_over`: **every root transition lies over the chain transition** (the square with the
  structure morphisms commutes);
* `constRootChainData`: for a constant coefficient `θ_i = c ∈ R` the law holds with `v_i = 1`,
  because the chain transition fixes `R` (`annulusChartTransitionInv_comp_awayCompletionHom`).
  This shows the data is satisfiable with the actual transition. It is NOT the cusp section.

SCOPE: the coefficient law for the actual signed cusp coefficients (`GateANodeCuspRoot.nodeCoeff`,
which is stated in the restricted-Laurent-series presentation of the overlap) is NOT proved here.
Nothing identifies the result with EtTh's `R_N`/`Y_N`/`s1`, the second action, all-`N` coherence,
`H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateARootChainActual

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue

variable (R : Type u) [CommRing R] (I : Ideal R) (q : R) (hI : I.FG)

theorem congrIdeal_isAdicHom {B : Type u} [CommRing B] {K₁ K₂ : Ideal B} (h : K₁ = K₂) :
    IsAdicHom (AdicCompletion.idealOfDefinition K₁) (AdicCompletion.idealOfDefinition K₂)
      (AdicCompletion.congrIdeal h).toRingHom := by
  subst h; exact Ideal.map_id _

theorem congrIdeal_symm_isAdicHom {B : Type u} [CommRing B] {K₁ K₂ : Ideal B} (h : K₁ = K₂) :
    IsAdicHom (AdicCompletion.idealOfDefinition K₂) (AdicCompletion.idealOfDefinition K₁)
      (AdicCompletion.congrIdeal h).symm.toRingHom := by
  subst h; exact Ideal.map_id _

/-- **The chain's ring-level overlap transition** `A{1/y} ≃+* A{1/x}`: completion transport,
inverse completed `𝔾m`-inversion, completion transport. -/
def chainTransitionEquiv : Ay R I q ≃+* Ax R I q :=
  (AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q)).trans
    ((annulusOverlapInversion R I q hI).symm.trans
      (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm)

/-- The transition as a ring map. -/
abbrev chainτ : Ay R I q →+* Ax R I q := (chainTransitionEquiv R I q hI).toRingHom

/-- Its inverse. -/
abbrev chainτinv : Ax R I q →+* Ay R I q := (chainTransitionEquiv R I q hI).symm.toRingHom

theorem chainTransitionEquiv_toRingHom : chainτ R I q hI =
    (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).symm.toRingHom.comp
      (((annulusOverlapInversion R I q hI).symm.toRingHom).comp
        (AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q)).toRingHom) := by
  rw [chainτ, chainTransitionEquiv, RingEquiv.toRingHom_trans, RingEquiv.toRingHom_trans,
    RingHom.comp_assoc]

theorem chainTransitionEquiv_symm_toRingHom : chainτinv R I q hI =
    (AdicCompletion.congrIdeal (annulusChartY_locIdeal_eq R I q)).symm.toRingHom.comp
      (((annulusOverlapInversion R I q hI).toRingHom).comp
        (AdicCompletion.congrIdeal (annulusChart_locIdeal_eq R I q)).toRingHom) := by
  rw [chainτinv, chainTransitionEquiv, RingEquiv.symm_trans, RingEquiv.symm_trans,
    RingEquiv.toRingHom_trans, RingEquiv.toRingHom_trans, RingEquiv.symm_symm,
    RingEquiv.symm_symm]

theorem chainτinv_comp_chainτ : (chainτinv R I q hI).comp (chainτ R I q hI) = RingHom.id _ :=
  RingHom.ext fun x => (chainTransitionEquiv R I q hI).symm_apply_apply x

theorem chainτ_comp_chainτinv : (chainτ R I q hI).comp (chainτinv R I q hI) = RingHom.id _ :=
  RingHom.ext fun x => (chainTransitionEquiv R I q hI).apply_symm_apply x

theorem chainτ_isAdicHom : IsAdicHom (Jy R I q) (Jx R I q) (chainτ R I q hI) := by
  rw [chainTransitionEquiv_toRingHom]
  exact IsAdicHom.comp (IsAdicHom.comp (congrIdeal_isAdicHom _)
    (annulusOverlapInversion_symm_isAdicHom R I q hI)) (congrIdeal_symm_isAdicHom _)

theorem chainτinv_isAdicHom : IsAdicHom (Jx R I q) (Jy R I q) (chainτinv R I q hI) := by
  rw [chainTransitionEquiv_symm_toRingHom]
  exact IsAdicHom.comp (IsAdicHom.comp (congrIdeal_isAdicHom _)
    (annulusOverlapInversion_isAdicHom R I q hI)) (congrIdeal_symm_isAdicHom _)

/-- **The formal spectrum of the ring-level transition is the chain's transition.** -/
theorem chainTransitionSpf_eq :
    (annulusChartTransitionInvSpf R I q hI).hom =
      locallyRingedSpaceMap (Jy R I q) (Jx R I q) (chainτ R I q hI)
        (chainτ_isAdicHom R I q hI).le_comap := by
  rw [annulusChartTransitionInvSpf, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    annulusChartDomainSpfX, annulusChartDomainSpfY, spfCongrIdeal_hom_eq, spfCongrIdeal_inv_eq,
    annulusOverlapInversionSpf_hom_eq, spf_comp_eq, spf_comp_eq]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ (chainTransitionEquiv_toRingHom R I q hI).symm

variable {N : ℕ}

/-- **Gluing data over the actual chain transition**: only the node coefficients, the root
multipliers and the coefficient law are inputs. -/
structure ActualRootChainData (N : ℕ) where
  /-- the node coefficients -/
  θ : ℤ → annulusAlgebra R I q
  /-- the root multipliers -/
  v : ℤ → (Ax R I q)ˣ
  /-- the coefficient law over the ACTUAL chain transition -/
  coeff : ∀ i, chainτ R I q hI (jy R I q (θ (i + 1))) = (v i : Ax R I q) ^ N * jx R I q (θ i)

/-- The abstract gluing data with the actual transition. -/
def ActualRootChainData.toRootChainData (E : ActualRootChainData R I q hI N) :
    RootChainData R I q N where
  θ := E.θ
  τ := chainτ R I q hI
  τinv := chainτinv R I q hI
  adic := chainτ_isAdicHom R I q hI
  adic_inv := chainτinv_isAdicHom R I q hI
  left_inv := chainτinv_comp_chainτ R I q hI
  right_inv := chainτ_comp_chainτinv R I q hI
  v := E.v
  coeff := E.coeff

/-- **The glued formal root cover over the actual chain transition.** -/
def ActualRootChainData.actualRootChainCover (E : ActualRootChainData R I q hI N) (hq : q ∈ I)
    (hN : 0 < N) [IsNoetherianRing R] : FormalScheme.{u} :=
  E.toRootChainData.rootChainCover hq hI hN

/-- **Every root transition lies over the actual chain transition.** -/
theorem ActualRootChainData.tFwd_over (E : ActualRootChainData R I q hI N) (i : ℤ) :
    (E.toRootChainData.tFwd i).hom ≫ structMap (Jy R I q) (jy R I q (E.θ (i + 1))) N =
      structMap (Jx R I q) (jx R I q (E.θ i)) N ≫ (annulusChartTransitionInvSpf R I q hI).hom := by
  rw [chainTransitionSpf_eq]
  exact formalBaseLift_over (Jy R I q) (Jx R I q) _ (chainτ_isAdicHom R I q hI) _ (E.coeff i)

/-- The actual chain transition fixes the image of `R`. -/
theorem chainτ_algebraMap (c : R) :
    chainτ R I q hI (jy R I q (algebraMap R _ c)) = jx R I q (algebraMap R _ c) := by
  have h := RingHom.congr_fun (annulusChartTransitionInv_comp_awayCompletionHom R I q hI) c
  rw [← chainTransitionEquiv_toRingHom] at h
  exact h

/-- For a constant coefficient `c ∈ R` the coefficient law holds with trivial multipliers. -/
def constRootChainData (c : R) : ActualRootChainData R I q hI N where
  θ := fun _ => algebraMap R (annulusAlgebra R I q) c
  v := fun _ => 1
  coeff := fun _ => by
    rw [Units.val_one, one_pow, one_mul]
    exact chainτ_algebraMap R I q hI c

end Iut.SourceFaithful.GateARootChainActual
