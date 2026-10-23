import GateARootChainToChain

/-!
# Gate A3(b): the global `μ_N` cover action on the glued formal root cover

For gluing data `E : ActualRootChainData` over the ACTUAL inversion transition, every `N`-th root of
unity `ζ` of the base `R` acts on each patch `Spf A[t]/(t^N - θ_i)` by `t ↦ ζ t`
(`GateACuspRootFormalChart.formalAction`). These patch actions agree on the overlaps, because the
overlap inclusions and the root transitions are `μ_N`-equivariant (`formalBaseLift_action`) and the
actual chain transition fixes the image of `R` (`chainτ_algebraMap`). Hence they glue:

* `rootChain_glue_rel`: the glue relation of the root cover, `fX i ≫ ι_i = tFwd i ≫ fY (i+1) ≫ ι_{i+1}`;
* `globalAction E hq hN ζ hζ`: the glued endomorphism of the root cover;
* `ι_globalAction`: on patch `i` it is `formalAction ζ` followed by the patch inclusion;
* `globalAction_over`: it lies over the ORIGINAL chain (commutes with `toTateChainInv`);
* `globalAction_one`, `globalAction_mul`: it is an action of the group `μ_N(R)`
  (contravariantly composed, as for the patch actions);
* the cusp specialization `cuspGlobalAction`.

SCOPE: this is the geometric `μ_N`-action of the root cover over the chain. It is NOT the second
(theta/Kummer) action of the source, and nothing here identifies the cover with EtTh's
`R_N`/`Y_N`/`s1`, all-`N` coherence, `H`-monodromy or `JointNativeAt`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateARootChainAction

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain

variable {R : Type u} [CommRing R] {I : Ideal R} {q : R} {N : ℕ}

/-- `formalAction` depends only on the value of the root of unity. -/
theorem formalAction_congr {A : Type u} [CommRing A] (J : Ideal A) (θ : A) (N : ℕ) {a b : A}
    (hab : a = b) (ha : a ^ N = 1) (hb : b ^ N = 1) :
    formalAction J θ N a ha = formalAction J θ N b hb := by
  subst hab; rfl

namespace RootChainDataGlueRel

variable (D : RootChainData R I q N) (hq : q ∈ I) (hI : I.FG) (hN : 0 < N) [IsNoetherianRing R]

/-- **The glue relation of the formal root cover on the forward overlap.** -/
theorem rootChain_glue_rel (i : ℤ) :
    D.fX i ≫ (D.formalGlueData hq hI hN).ι ⟨i⟩ =
      (D.tFwd i).hom ≫ D.fY (i + 1) ≫ (D.formalGlueData hq hI hN).ι ⟨i + 1⟩ := by
  have hij : (⟨i⟩ : ULift.{u} ℤ) ≠ ⟨i + 1⟩ := fun h => by
    have := congrArg ULift.down h; simp at this
  have key := CategoryTheory.GlueData.ofGlueData'_ι_comp (D.glueData' hq hI hN) ⟨i⟩ ⟨i + 1⟩ hij
  have h1 : (⟨i + 1⟩ : ULift.{u} ℤ).down - (⟨i⟩ : ULift.{u} ℤ).down = 1 := by simp
  simp only [RootChainData.glueData'] at key
  rw [D.F_forward h1, RootChainData.T, dif_pos h1,
    D.F_backward (i := ⟨i + 1⟩) (j := ⟨i⟩) (by simp)] at key
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at key
  exact (cancel_epi _).mp key

end RootChainDataGlueRel

namespace ActualRootChainData

/-- `ζ` in the node ring. -/
abbrev ζA (ζ : R) : annulusAlgebra R I q := algebraMap R (annulusAlgebra R I q) ζ

theorem ζA_pow (ζ : R) (hζ : ζ ^ N = 1) : ζA (I := I) (q := q) ζ ^ N = 1 := by
  rw [← map_pow, hζ, map_one]

theorem jx_ζA_pow (ζ : R) (hζ : ζ ^ N = 1) : jx R I q (ζA (I := I) (q := q) ζ) ^ N = 1 := by
  rw [← map_pow, ζA_pow ζ hζ, map_one]

theorem jy_ζA_pow (ζ : R) (hζ : ζ ^ N = 1) : jy R I q (ζA (I := I) (q := q) ζ) ^ N = 1 := by
  rw [← map_pow, ζA_pow ζ hζ, map_one]


variable {hI : I.FG} (E : ActualRootChainData R I q hI N) (hq : q ∈ I) (hN : 0 < N)
  [IsNoetherianRing R]

/-- The patch action of `ζ` on patch `i`. -/
abbrev patchAction (ζ : R) (hζ : ζ ^ N = 1) (i : ℤ) : E.toRootChainData.U i ⟶ E.toRootChainData.U i :=
  formalAction (J R I q) (E.toRootChainData.θ i) N (ζA ζ) (ζA_pow ζ hζ)

omit [IsNoetherianRing R] in
/-- The overlap inclusion `fX` is equivariant. -/
theorem fX_equivariant (ζ : R) (hζ : ζ ^ N = 1) (i : ℤ) :
    formalAction (Jx R I q) (jx R I q (E.toRootChainData.θ i)) N (jx R I q (ζA ζ))
        (jx_ζA_pow ζ hζ) ≫ E.toRootChainData.fX i =
      E.toRootChainData.fX i ≫ patchAction E ζ hζ i :=
  formalBaseLift_action (J R I q) (Jx R I q) (jx R I q) (map_awayCompletionHom _ _) 1 _ (ζA ζ)
    (ζA_pow ζ hζ)

omit [IsNoetherianRing R] in
/-- The overlap inclusion `fY` is equivariant. -/
theorem fY_equivariant (ζ : R) (hζ : ζ ^ N = 1) (i : ℤ) :
    formalAction (Jy R I q) (jy R I q (E.toRootChainData.θ i)) N (jy R I q (ζA ζ))
        (jy_ζA_pow ζ hζ) ≫ E.toRootChainData.fY i =
      E.toRootChainData.fY i ≫ patchAction E ζ hζ i :=
  formalBaseLift_action (J R I q) (Jy R I q) (jy R I q) (map_awayCompletionHom _ _) 1 _ (ζA ζ)
    (ζA_pow ζ hζ)

omit [IsNoetherianRing R] in
/-- The root transition is equivariant (the actual chain transition fixes `ζ ∈ R`). -/
theorem tFwd_equivariant (ζ : R) (hζ : ζ ^ N = 1) (i : ℤ) :
    formalAction (Jx R I q) (jx R I q (E.toRootChainData.θ i)) N (jx R I q (ζA ζ))
        (jx_ζA_pow ζ hζ) ≫ (E.toRootChainData.tFwd i).hom =
      (E.toRootChainData.tFwd i).hom ≫
        formalAction (Jy R I q) (jy R I q (E.toRootChainData.θ (i + 1))) N (jy R I q (ζA ζ))
          (jy_ζA_pow ζ hζ) := by
  have hτ : E.toRootChainData.τ (jy R I q (ζA ζ)) = jx R I q (ζA ζ) :=
    chainτ_algebraMap R I q hI ζ
  rw [formalAction_congr (Jx R I q) _ N hτ.symm (jx_ζA_pow ζ hζ) (by rw [hτ]; exact jx_ζA_pow ζ hζ)]
  exact formalBaseLift_action (Jy R I q) (Jx R I q) E.toRootChainData.τ E.toRootChainData.adic
    (E.toRootChainData.v i : Ax R I q) (E.toRootChainData.coeff i) (jy R I q (ζA ζ))
    (jy_ζA_pow ζ hζ)

/-- **The patch actions agree on the overlaps.** -/
theorem patchAction_forward (ζ : R) (hζ : ζ ^ N = 1) (i : ℤ) :
    E.toRootChainData.fX i ≫ patchAction E ζ hζ i ≫
        (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i⟩ =
      (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) ≫
        patchAction E ζ hζ (i + 1) ≫ (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i + 1⟩ := by
  rw [← Category.assoc, ← fX_equivariant E ζ hζ i, Category.assoc,
    RootChainDataGlueRel.rootChain_glue_rel E.toRootChainData hq hI hN i,
    ← Category.assoc (E.toRootChainData.fY (i + 1)), ← fY_equivariant E ζ hζ (i + 1),
    ← Category.assoc, ← Category.assoc, tFwd_equivariant E ζ hζ i]
  simp only [Category.assoc]

/-- **The global `μ_N` action of `ζ` on the glued formal root cover.** -/
def globalAction (ζ : R) (hζ : ζ ^ N = 1) :
    (E.actualRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (E.actualRootChainCover R I q hI hq hN).toLocallyRingedSpace :=
  RootChainDataGlue.glue E.toRootChainData hq hI hN
    (fun i => patchAction E ζ hζ i.down ≫ (E.toRootChainData.formalGlueData hq hI hN).ι i)
    (patchAction_forward E hq hN ζ hζ)

theorem ι_globalAction (ζ : R) (hζ : ζ ^ N = 1) (i : ULift.{u} ℤ) :
    (E.toRootChainData.formalGlueData hq hI hN).ι i ≫ globalAction E hq hN ζ hζ =
      patchAction E ζ hζ i.down ≫ (E.toRootChainData.formalGlueData hq hI hN).ι i :=
  RootChainDataGlue.ι_glue _ _ _ _ _ _ i

/-- **The global action lies over the original chain.** -/
theorem globalAction_over (ζ : R) (hζ : ζ ^ N = 1) :
    globalAction E hq hN ζ hζ ≫ ActualRootChainData.toTateChainInv E hq hN =
      ActualRootChainData.toTateChainInv E hq hN :=
  (E.toRootChainData.formalGlueData hq hI hN).hom_ext fun i => by
    have e1 := ι_globalAction E hq hN ζ hζ i
    have e2 := ActualRootChainData.ι_toTateChainInv E hq hN i
    have e3 : patchAction E ζ hζ i.down ≫ structMap (J R I q) (E.toRootChainData.θ i.down) N =
        structMap (J R I q) (E.toRootChainData.θ i.down) N :=
      formalAction_over _ _ _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ActualRootChainData.toTateChainInv E hq hN) e1).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchAction E ζ hζ i.down ≫ ·) e2).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ιT R I q hq hI i) e3).trans e2.symm)))))

/-- The trivial root of unity acts trivially. -/
theorem globalAction_one :
    globalAction E hq hN 1 (one_pow N) = 𝟙 _ :=
  (E.toRootChainData.formalGlueData hq hI hN).hom_ext fun i => by
    have e1 := ι_globalAction E hq hN 1 (one_pow N) i
    have e3 : patchAction E 1 (one_pow N) i.down = 𝟙 _ := by
      rw [patchAction, formalAction_congr (J R I q) _ N
        (map_one (algebraMap R (annulusAlgebra R I q))) _ (one_pow N)]
      exact formalAction_one _
    exact e1.trans ((congrArg (· ≫ (E.toRootChainData.formalGlueData hq hI hN).ι i) e3).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- **Action law**: `act(η) ≫ act(ζ) = act(ζ η)`. -/
theorem globalAction_mul (ζ : R) (hζ : ζ ^ N = 1) (η : R) (hη : η ^ N = 1) :
    globalAction E hq hN η hη ≫ globalAction E hq hN ζ hζ =
      globalAction E hq hN (ζ * η) (by rw [mul_pow, hζ, hη, one_mul]) :=
  (E.toRootChainData.formalGlueData hq hI hN).hom_ext fun i => by
    have eη := ι_globalAction E hq hN η hη i
    have eζ := ι_globalAction E hq hN ζ hζ i
    have eζη := ι_globalAction E hq hN (ζ * η) (by rw [mul_pow, hζ, hη, one_mul]) i
    have e3 : patchAction E η hη i.down ≫ patchAction E ζ hζ i.down =
        patchAction E (ζ * η) (by rw [mul_pow, hζ, hη, one_mul]) i.down := by
      rw [patchAction, patchAction, patchAction, formalAction_mul]
      exact formalAction_congr (J R I q) _ N
        (map_mul (algebraMap R (annulusAlgebra R I q)) ζ η).symm _ _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalAction E hq hN ζ hζ) eη).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchAction E η hη i.down ≫ ·) eζ).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (E.toRootChainData.formalGlueData hq hI hN).ι i) e3).trans eζη.symm)))))

end ActualRootChainData

section Cusp

open GateARootChainCuspCoeff GateANodeCuspRoot

variable (R I q) (hI : I.FG) [IsNoetherianRing R] (hq : q ∈ I) {N : ℕ} (hN : 0 < N)

/-- **The global `μ_N` action on the actual cusp root cover**, over the original chain. -/
def cuspGlobalAction (ζ : R) (hζ : ζ ^ N = 1) :
    (cuspRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (cuspRootChainCover R I q hI hq hN).toLocallyRingedSpace :=
  ActualRootChainData.globalAction (cuspRootChainData R I q hI hq hN) hq hN ζ hζ

theorem cuspGlobalAction_over (ζ : R) (hζ : ζ ^ N = 1) :
    cuspGlobalAction R I q hI hq hN ζ hζ ≫ cuspRootChainToChain R I q hI hq hN =
      cuspRootChainToChain R I q hI hq hN :=
  ActualRootChainData.globalAction_over _ hq hN ζ hζ

end Cusp

end Iut.SourceFaithful.GateARootChainAction

#print axioms Iut.SourceFaithful.GateARootChainAction.ActualRootChainData.globalAction_over
#print axioms Iut.SourceFaithful.GateARootChainAction.ActualRootChainData.globalAction_mul
#print axioms Iut.SourceFaithful.GateARootChainAction.ActualRootChainData.globalAction_one
#print axioms Iut.SourceFaithful.GateARootChainAction.cuspGlobalAction_over
