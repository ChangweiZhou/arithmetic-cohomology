import GateACuspRootCoverGraded
import GateACuspThetaPowerLine
import GateANodeCuspRoot

/-!
# Gate A3: the glued cusp root cover on the ACTUAL formal root chain

Specializes `GateACuspRootCover` to the SAME actual inversion-glued formal root chain
`Y = sourceSpace D w htwo hw` (original integer base, original prescribed root parameter), its
actual node cover `nodeOpen`, the degree-one line cocycle `linearCocycle` (`L = degreeOneLine`)
and the signed cusp theta coefficients `signedCoefficient` of the constructed section
`signedCuspSection : O ⟶ L^{⊗N}` (`GateACuspThetaPowerLine`, here with `M = N`).

* `cuspSectionData`: the gluing data; its compatibility is DERIVED from the checked
  `signed_compatibility` and `powerCocycle_eq_pow` (no premise).
* `RootCover hN W`: the glued root cover over an open `W` (compatible families of local root
  algebra elements, `t_i = T · t_{i+1}`); restriction ring maps, functoriality, structure map and
  the `μ_N` action are inherited from `GateACuspRootCover`.
* `rootCover_existsUnique_gluing`: the glued root cover satisfies the sheaf condition.
* `rootCoverGraded`: the glued root cover over `W` is `⊕_{k<N} Γ(W, L^{⊗-k})` with
  `L = degreeOneLine` (`negLine_eq`).
* `nodeIso`: on each actual node `U_k`, `RootCover hN U_k ≃+* Γ(U_k)[t]/(t^N - θ_k)`.
* `nodeChartHom`: the checked node root algebra `OriginalNodeRootAlg` of `GateANodeCuspRoot`
  (over the completed node ring `annulusAlgebra`) maps into `RootCover hN U_k` through the
  original node chart `nodeSectionFull`, sending the node root to the glued root
  (`nodeChartHom_root`), and equivariantly for the `μ_N` action of the original base
  (`nodeChartHom_action`).

SCOPE (unchanged boundary): this glues the ring-level root data on the SAME actual chain. It
does NOT identify the chain/cusps/`degreeOneLine`/section with EtTh's `Y_N`/cusps/`L_N`/`s1`,
does NOT construct the second (theta/Kummer) action, all-`N` coherence, the comparison with the
pinned tempered model, canonical eta, or `JointNativeAt`. The root cover is formal: the root
torsor is étale only off the cusp divisor, which is not inverted here.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Polynomial
universe u

namespace Iut.SourceFaithful.GateAOriginalCuspRootCover

open NumberField Iut.LocalConstruct ActualNativeTateBase ActualOriginalTateChain
  LocalSourceBindingFormalThetaDomain LocalSourceBindingFormalOverlapUnits
  GateAThetaLine GateAOriginalDegreeOneLine GateACuspThetaSectionCompat
  GateAOriginalCuspThetaSection GateACuspThetaPowerLine
  GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootCover

/-- Powers of cocycles are computed pointwise. -/
theorem modCocycle_pow_g {Y : LocallyRingedSpace.{u}} {ι : Type}
    {V : ι → Opens Y.toPresheafedSpace} (c : LocallyRingedSpace.ModCocycle V) (n : ℕ)
    (i j : ι) : (c ^ n).g i j = c.g i j ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, pow_succ, LocallyRingedSpace.ModCocycle.mul_g, ih]

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

variable {N : ℕ}

theorem powerTransition_eq (i j : ℤ) :
    genTransition (powerUnits D w htwo hw N) i j = (linearCocycle D w htwo hw).g i j ^ N := by
  change (powerCocycle D w htwo hw N).g i j = _
  rw [powerCocycle_eq_pow, modCocycle_pow_g]

/-- **The gluing data of the constructed cusp section on the actual chain**: the degree-one
cocycle and the signed cusp theta coefficients; compatibility is derived, not assumed. -/
def cuspSectionData (hN : 0 < N) : CuspSectionData (nodeOpen D w htwo hw) N where
  c := linearCocycle D w htwo hw
  θ := signedCoefficient D w htwo hw hN
  compat i j := by
    have h := signed_compatibility D w htwo hw hN i j
    rw [powerTransition_eq] at h
    exact h

/-- **The glued cusp root cover over an open `W` of the actual chain.** -/
abbrev RootCover (hN : 0 < N) (W : Opens (Y D w htwo hw)) :=
  (cuspSectionData D w htwo hw hN).rootCover W

/-- **Sheaf condition** for the glued cusp root cover on the actual chain: compatible sections on
an open cover glue uniquely. -/
theorem rootCover_existsUnique_gluing (hN : 0 < N) {α : Type u}
    (U : α → Opens (Y D w htwo hw)) {W : Opens (Y D w htwo hw)} (hU : ∀ a, U a ≤ W)
    (hcov : W ≤ iSup U) (s : ∀ a, RootCover D w htwo hw hN (U a))
    (hs : ∀ a b, (cuspSectionData D w htwo hw hN).rootCoverRes
        (inf_le_left : U a ⊓ U b ≤ U a) (s a) =
      (cuspSectionData D w htwo hw hN).rootCoverRes (inf_le_right : U a ⊓ U b ≤ U b) (s b)) :
    ∃! r : RootCover D w htwo hw hN W,
      ∀ a, (cuspSectionData D w htwo hw hN).rootCoverRes (hU a) r = s a :=
  (cuspSectionData D w htwo hw hN).rootCover_existsUnique_gluing hN U hU hcov s hs

/-- The graded pieces are the negative powers `L^{⊗-k}` of the degree-one line
`L = degreeOneLine` (Oka twist of the unit module by `linearCocycle⁻¹ ^ k`). -/
theorem negLine_eq (hN : 0 < N) (k : ℕ) :
    (cuspSectionData D w htwo hw hN).negLine k =
      LocallyRingedSpace.modTwist (SheafOfModules.unit (Y D w htwo hw).ringSheaf)
        ((linearCocycle D w htwo hw)⁻¹ ^ k) := rfl

/-- **Graded decomposition on the actual chain**: the glued root cover over `W` is
`⊕_{k<N} Γ(W, L^{⊗-k})`, `L = degreeOneLine`. -/
def rootCoverGraded (hN : 0 < N) (W : Opens (Y D w htwo hw)) :
    RootCover D w htwo hw hN W ≃+
      (∀ k : Fin N, ((cuspSectionData D w htwo hw hN).negLine k).val.obj (op W)) :=
  (cuspSectionData D w htwo hw hN).gradedEquiv hN W

/-- On each actual node the glued root cover is the local root algebra. -/
def nodeIso (hN : 0 < N) (k : ℤ) :
    RootCover D w htwo hw hN (nodeOpen D w htwo hw k) ≃+*
      (cuspSectionData D w htwo hw hN).Comp (nodeOpen D w htwo hw k) k :=
  (cuspSectionData D w htwo hw hN).localIso (le_refl _)

/-! ### Comparison with the checked node root algebras -/

theorem sgn_eq (i : ℤ) : (GateANodeCuspRoot.sgn i : ℤ) = GateACuspThetaPowerLine.sgn i := by
  induction i using Int.induction_on with
  | zero => simp [GateANodeCuspRoot.sgn, GateACuspThetaPowerLine.sgn]
  | succ i ih => rw [GateANodeCuspRoot.sgn_succ, GateACuspThetaPowerLine.sgn_succ, ih]
  | pred i ih =>
    have h1 := GateANodeCuspRoot.sgn_succ (-(i : ℤ) - 1)
    have h2 := GateACuspThetaPowerLine.sgn_succ (-(i : ℤ) - 1)
    rw [sub_add_cancel] at h1 h2
    rw [ih] at h1
    linarith

/-- The original node chart into the sections of the actual node. -/
def nodeChart (k : ℤ) : NodeRing D w htwo hw →+* Γy (Y D w htwo hw) (nodeOpen D w htwo hw k) :=
  nodeSectionFull D w htwo hw ⟨k⟩

theorem nodeChart_nodeCoeff (hN : 0 < N) (k : ℤ) :
    nodeChart D w htwo hw k
        (GateANodeCuspRoot.nodeCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (parameter_mem D w htwo hw) hN k) =
      signedCoefficient D w htwo hw hN k := by
  rw [GateANodeCuspRoot.nodeCoeff, map_mul, map_intCast, signedCoefficient, sgn_eq]
  rfl

/-- The base map from the completed node ring to the `k`-th local component over `U_k`. -/
def nodeBase (k : ℤ) :
    NodeRing D w htwo hw →+* Γy (Y D w htwo hw) (nodeOpen D w htwo hw k ⊓ nodeOpen D w htwo hw k) :=
  (ρ (inf_le_left : nodeOpen D w htwo hw k ⊓ nodeOpen D w htwo hw k ≤ nodeOpen D w htwo hw k)).comp
    (nodeChart D w htwo hw k)

theorem nodeBase_nodeCoeff (hN : 0 < N) (k : ℤ) :
    nodeBase D w htwo hw k
        (GateANodeCuspRoot.nodeCoeff (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
          (parameter_mem D w htwo hw) hN k) =
      1 ^ N * (cuspSectionData D w htwo hw hN).θr k
        (inf_le_right : nodeOpen D w htwo hw k ⊓ nodeOpen D w htwo hw k ≤ nodeOpen D w htwo hw k) := by
  rw [one_pow, one_mul, nodeBase, RingHom.comp_apply, nodeChart_nodeCoeff]
  rfl

/-- **The checked node root algebra maps into the glued root cover over the node.** -/
def nodeChartHom (hN : 0 < N) (k : ℤ) :
    GateANodeCuspRoot.OriginalNodeRootAlg D w htwo hw hN k →+*
      RootCover D w htwo hw hN (nodeOpen D w htwo hw k) :=
  ((cuspSectionData D w htwo hw hN).extend (le_refl (nodeOpen D w htwo hw k))).comp
    (baseLift (nodeBase D w htwo hw k) 1 (nodeBase_nodeCoeff D w htwo hw hN k))

theorem nodeIso_nodeChartHom (hN : 0 < N) (k : ℤ)
    (x : GateANodeCuspRoot.OriginalNodeRootAlg D w htwo hw hN k) :
    nodeIso D w htwo hw hN k (nodeChartHom D w htwo hw hN k x) =
      baseLift (nodeBase D w htwo hw k) 1 (nodeBase_nodeCoeff D w htwo hw hN k) x :=
  congrArg (fun φ => φ (baseLift (nodeBase D w htwo hw k) 1
    (nodeBase_nodeCoeff D w htwo hw hN k) x))
    ((cuspSectionData D w htwo hw hN).proj_extend (le_refl (nodeOpen D w htwo hw k)))

/-- The node root goes to the glued root (in the node chart). -/
theorem nodeChartHom_root (hN : 0 < N) (k : ℤ) :
    nodeIso D w htwo hw hN k (nodeChartHom D w htwo hw hN k (AdjoinRoot.root _)) =
      AdjoinRoot.root _ := by
  rw [nodeIso_nodeChartHom, baseLift_root, map_one, one_mul]

/-- **`μ_N`-equivariance**: for an `N`-th root of unity `ζ` of the original base, the node
cover action corresponds to the glued cover action of the image of `ζ` on the node. -/
theorem nodeChartHom_action (hN : 0 < N) (k : ℤ) (ζ : Integers D w) (hζ : ζ ^ N = 1)
    (x : GateANodeCuspRoot.OriginalNodeRootAlg D w htwo hw hN k) :
    nodeChartHom D w htwo hw hN k
        (rootActionHom _ N (algebraMap (Integers D w) (NodeRing D w htwo hw) ζ)
          (by rw [← map_pow, hζ, map_one]) x) =
      (cuspSectionData D w htwo hw hN).coverAction
        (nodeChart D w htwo hw k (algebraMap (Integers D w) (NodeRing D w htwo hw) ζ))
        (by rw [← map_pow, ← map_pow, hζ, map_one, map_one])
        (nodeChartHom D w htwo hw hN k x) := by
  apply (nodeIso D w htwo hw hN k).injective
  have hL := nodeIso_nodeChartHom D w htwo hw hN k
    (rootActionHom _ N (algebraMap (Integers D w) (NodeRing D w htwo hw) ζ)
      (by rw [← map_pow, hζ, map_one]) x)
  have hR := nodeIso_nodeChartHom D w htwo hw hN k x
  have hA := congrArg (fun φ => φ x) (baseLift_action (nodeBase D w htwo hw k) 1
    (nodeBase_nodeCoeff D w htwo hw hN k)
    (algebraMap (Integers D w) (NodeRing D w htwo hw) ζ) (by rw [← map_pow, hζ, map_one]))
  simp only [RingHom.comp_apply] at hA
  refine hL.trans (hA.trans ?_)
  refine (congrArg _ hR).symm.trans ?_
  rfl

end Iut.SourceFaithful.GateAOriginalCuspRootCover
#print axioms Iut.SourceFaithful.GateAOriginalCuspRootCover.cuspSectionData
#print axioms Iut.SourceFaithful.GateAOriginalCuspRootCover.nodeIso
#print axioms Iut.SourceFaithful.GateAOriginalCuspRootCover.rootCoverGraded
#print axioms Iut.SourceFaithful.GateAOriginalCuspRootCover.rootCover_existsUnique_gluing
#print axioms Iut.SourceFaithful.GateAOriginalCuspRootCover.nodeChartHom_root
#print axioms Iut.SourceFaithful.GateAOriginalCuspRootCover.nodeChartHom_action
