import GateARootChainAction
import GateANodeCuspRootShift

/-!
# Gate A, obligation 2 (component): the chain-shift lift GLUED on the formal root cover

The node-level chain-shift lift `t_{i+1} ↦ u · t_i` (`GateANodeCuspRootShift`) is here glued to an
endomorphism of the whole glued formal root cover, lying over the index shift `i ↦ i+1` of the
ORIGINAL inversion-glued chain. Requirements on the gluing data `E`:
`θ_{i+1} = u^N θ_i` with `u` a constant of the base, and constant root multipliers
(`v_{i+1} = v_i`), both satisfied by the actual cusp data when `u^N = -1`.

* `shiftPatch`: `Spf A[t]/(t^N - θ_i) ⟶ Spf A[t]/(t^N - θ_{i+1})` (ring map `t_{i+1} ↦ u t_i`);
* `globalShift`: the glued endomorphism; `ι_globalShift` its patch description;
* `globalShift_over`: patch `i` is sent over chart `i+1` of the original chain;
* `globalShift_action`: it commutes with the geometric `μ_N` action `globalAction`;
* `globalShift_choice`: two shift roots `u`, `u ζ` give lifts differing exactly by the `μ_N`
  action of `ζ` (the lift of the translation is unique up to `μ_N`);
* `cuspGlobalShift` and its laws for the actual cusp root cover.

SCOPE: this is the translation part of the source `Π_X`-action of EtTh Prop. 1.1(ii), now glued.
The deck part (`Δ_Y/Δ_{Y_N}`, `x ↦ ζ x`, lifted by `t_i ↦ ζ^{-i} t_i`) and the comparison of the
resulting action with the theta trivialization are NOT constructed here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FormalSpectrum

universe u

namespace Iut.SourceFaithful.GateAGluedShift

open GateACuspRootAlgebra GateACuspRootSymmetry GateACuspRootFormalChart
  GateANodeRootFormalOverlap GateARootChainGlue GateARootChainActual GateARootChainToChain
  GateARootChainAction GateARootChainAction.ActualRootChainData

variable {R : Type u} [CommRing R] {I : Ideal R} {q : R} {N : ℕ} {hI : I.FG}
  (E : ActualRootChainData R I q hI N) (hq : q ∈ I) (hN : 0 < N) [IsNoetherianRing R]

/-- Shift hypotheses on gluing data: `θ_{i+1} = u^N θ_i` and constant root multipliers. -/
structure ShiftData (E : ActualRootChainData R I q hI N) (u : R) : Prop where
  coeff : ∀ i, (RingHom.id _) (E.θ (i + 1)) = (ζA (I := I) (q := q) u) ^ N * E.θ i
  mult : ∀ i, (E.v (i + 1) : Ax R I q) = E.v i

variable {u : R}

/-- **The shift patch map** `U_i ⟶ U_{i+1}`, ring map `t_{i+1} ↦ u t_i`. -/
abbrev shiftPatch (hs : ShiftData E u) (i : ℤ) :
    E.toRootChainData.U i ⟶ E.toRootChainData.U (i + 1) :=
  formalBaseLift (J R I q) (J R I q) (RingHom.id _) (IsAdicHom.id _) (ζA u) (hs.coeff i)

omit [IsNoetherianRing R] in
theorem jx_coeff (hs : ShiftData E u) (i : ℤ) :
    (RingHom.id _) (jx R I q (E.θ (i + 1))) =
      (jx R I q (ζA (I := I) (q := q) u)) ^ N * jx R I q (E.θ i) := by
  have := congrArg (jx R I q) (hs.coeff i)
  rw [RingHom.id_apply] at this ⊢
  rw [this, map_mul, map_pow]

/-- The shift on the `x`-overlap root charts, `Vx i ⟶ Vx (i+1)`. -/
abbrev shiftX (hs : ShiftData E u) (i : ℤ) :
    E.toRootChainData.Vx i ⟶ E.toRootChainData.Vx (i + 1) :=
  formalBaseLift (Jx R I q) (Jx R I q) (RingHom.id _) (IsAdicHom.id _) (jx R I q (ζA u))
    (jx_coeff E hs i)

omit [IsNoetherianRing R] in
theorem fX_shift (hs : ShiftData E u) (i : ℤ) :
    E.toRootChainData.fX i ≫ shiftPatch E hs i =
      shiftX E hs i ≫ E.toRootChainData.fX (i + 1) :=
  (formalBaseLift_comp (J R I q) (J R I q) (Jx R I q) (RingHom.id _) (jx R I q) (IsAdicHom.id _)
      (map_awayCompletionHom _ _) (ζA u) 1 (hs.coeff i) _).trans
    ((FormalSpectrum.locallyRingedSpaceMap_congr _ _ _ _ _ _
      (baseLift_congr rfl (by rw [mul_one, RingHom.id_apply, one_mul]) _ _)).trans
    (formalBaseLift_comp (J R I q) (Jx R I q) (Jx R I q) (jx R I q) (RingHom.id _)
      (map_awayCompletionHom _ _) (IsAdicHom.id _) 1 (jx R I q (ζA u)) _ (jx_coeff E hs i)).symm)

omit [IsNoetherianRing R] in
theorem tFwd_fY (i : ℤ) :
    (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) =
      formalBaseLift (J R I q) (Jx R I q) ((chainτ R I q hI).comp (jy R I q))
        (IsAdicHom.comp (map_awayCompletionHom _ _) (chainτ_isAdicHom R I q hI))
        (chainτ R I q hI 1 * (E.v i : Ax R I q)) (by
          simp only [RingHom.comp_apply, map_one, one_mul]; exact E.coeff i) :=
  formalBaseLift_comp (J R I q) (Jy R I q) (Jx R I q) (jy R I q) (chainτ R I q hI)
    (map_awayCompletionHom _ _) (chainτ_isAdicHom R I q hI) 1 (E.v i : Ax R I q) _ (E.coeff i)

omit [IsNoetherianRing R] in
theorem shift_sigma :
    (RingHom.id (Ax R I q)).comp ((chainτ R I q hI).comp (jy R I q)) =
      ((chainτ R I q hI).comp (jy R I q)).comp (RingHom.id _) :=
  (RingHom.id_comp _).trans (RingHom.comp_id _).symm

omit [IsNoetherianRing R] in
theorem shift_mult (hs : ShiftData E u) (i : ℤ) :
    (RingHom.id (Ax R I q)) (chainτ R I q hI 1 * (E.v (i + 1) : Ax R I q)) * jx R I q (ζA u) =
      ((chainτ R I q hI).comp (jy R I q)) (ζA u) * (chainτ R I q hI 1 * (E.v i : Ax R I q)) := by
  have hτ : chainτ R I q hI (jy R I q (ζA u)) = jx R I q (ζA u) := chainτ_algebraMap R I q hI u
  rw [RingHom.id_apply, RingHom.comp_apply, hτ, map_one, one_mul, one_mul, hs.mult i, mul_comm]

omit [IsNoetherianRing R] in
theorem tFwd_shift (hs : ShiftData E u) (i : ℤ) :
    shiftX E hs i ≫ (E.toRootChainData.tFwd (i + 1)).hom ≫ E.toRootChainData.fY (i + 1 + 1) =
      (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) ≫
        shiftPatch E hs (i + 1) :=
  (congrArg (shiftX E hs i ≫ ·) (tFwd_fY E (i + 1))).trans <|
  (formalBaseLift_comp (J R I q) (Jx R I q) (Jx R I q) ((chainτ R I q hI).comp (jy R I q))
    (RingHom.id _) _ (IsAdicHom.id _) _ (jx R I q (ζA u)) _ (jx_coeff E hs i)).trans <|
  (FormalSpectrum.locallyRingedSpaceMap_congr _ _ _ _ _ _
    (baseLift_congr (shift_sigma (hI := hI)) (shift_mult E hs i) _ _)).trans <|
  (formalBaseLift_comp (J R I q) (J R I q) (Jx R I q) (RingHom.id _)
    ((chainτ R I q hI).comp (jy R I q)) (IsAdicHom.id _) _ (ζA u) _ (hs.coeff (i + 1)) _).symm.trans <|
  (congrArg (· ≫ shiftPatch E hs (i + 1)) (tFwd_fY E i).symm).trans (Category.assoc _ _ _)

/-- **The shifted patch maps agree on the overlaps.** -/
theorem shift_forward (hs : ShiftData E u) (i : ℤ) :
    E.toRootChainData.fX i ≫ shiftPatch E hs i ≫
        (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i + 1⟩ =
      (E.toRootChainData.tFwd i).hom ≫ E.toRootChainData.fY (i + 1) ≫
        shiftPatch E hs (i + 1) ≫ (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i + 1 + 1⟩ := by
  rw [← Category.assoc, fX_shift E hs i, Category.assoc,
    GateARootChainAction.RootChainDataGlueRel.rootChain_glue_rel E.toRootChainData hq hI hN (i + 1)]
  simp only [← Category.assoc]
  congr 1
  simp only [Category.assoc]
  exact tFwd_shift E hs i

/-- **The chain-shift lift glued on the whole formal root cover.** -/
def globalShift (hs : ShiftData E u) :
    (E.actualRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (E.actualRootChainCover R I q hI hq hN).toLocallyRingedSpace :=
  RootChainDataGlue.glue E.toRootChainData hq hI hN
    (fun i => shiftPatch E hs i.down ≫ (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i.down + 1⟩)
    (shift_forward E hq hN hs)

theorem ι_globalShift (hs : ShiftData E u) (i : ULift.{u} ℤ) :
    (E.toRootChainData.formalGlueData hq hI hN).ι i ≫ globalShift E hq hN hs =
      shiftPatch E hs i.down ≫ (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i.down + 1⟩ :=
  RootChainDataGlue.ι_glue _ _ _ _ _ _ i

/-- **The glued shift lies over the index shift of the ORIGINAL chain**: patch `i` is carried
into chart `i+1` of the original inversion-glued chain, by the identity on node coordinates. -/
theorem globalShift_over (hs : ShiftData E u) (i : ULift.{u} ℤ) :
    (E.toRootChainData.formalGlueData hq hI hN).ι i ≫ globalShift E hq hN hs ≫
        ActualRootChainData.toTateChainInv E hq hN =
      structMap (J R I q) (E.toRootChainData.θ i.down) N ≫ ιT R I q hq hI ⟨i.down + 1⟩ := by
  have e1 := ι_globalShift E hq hN hs i
  have e2 := ActualRootChainData.ι_toTateChainInv E hq hN ⟨i.down + 1⟩
  have e3 : shiftPatch E hs i.down ≫ structMap (J R I q) (E.toRootChainData.θ (i.down + 1)) N =
      structMap (J R I q) (E.toRootChainData.θ i.down) N := by
    rw [formalBaseLift_over, baseMap, FormalSpectrum.locallyRingedSpaceMap_id, Category.comp_id]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ActualRootChainData.toTateChainInv E hq hN) e1).trans
    ((Category.assoc _ _ _).trans
    ((congrArg (shiftPatch E hs i.down ≫ ·) e2).trans
    ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ιT R I q hq hI ⟨i.down + 1⟩) e3)))))

/-- **The glued shift commutes with the geometric `μ_N` action.** -/
theorem globalShift_action (hs : ShiftData E u) (ζ : R) (hζ : ζ ^ N = 1) :
    globalAction E hq hN ζ hζ ≫ globalShift E hq hN hs =
      globalShift E hq hN hs ≫ globalAction E hq hN ζ hζ :=
  (E.toRootChainData.formalGlueData hq hI hN).hom_ext fun i => by
    have ea := ι_globalAction E hq hN ζ hζ i
    have ea' := ι_globalAction E hq hN ζ hζ ⟨i.down + 1⟩
    have es := ι_globalShift E hq hN hs i
    have e3 : patchAction E ζ hζ i.down ≫ shiftPatch E hs i.down =
        shiftPatch E hs i.down ≫ patchAction E ζ hζ (i.down + 1) :=
      (formalBaseLift_comp (J R I q) (J R I q) (J R I q) (RingHom.id _) (RingHom.id _)
          (IsAdicHom.id _) (IsAdicHom.id _) (ζA u) (ζA ζ) (hs.coeff i.down) _).trans
        ((FormalSpectrum.locallyRingedSpaceMap_congr _ _ _ _ _ _
          (baseLift_congr rfl (by simp only [RingHom.id_apply]; exact mul_comm _ _) _ _)).trans
        (formalBaseLift_comp (J R I q) (J R I q) (J R I q) (RingHom.id _) (RingHom.id _)
          (IsAdicHom.id _) (IsAdicHom.id _) (ζA ζ) (ζA u) _ (hs.coeff i.down)).symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalShift E hq hN hs) ea).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchAction E ζ hζ i.down ≫ ·) es).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i.down + 1⟩) e3).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (shiftPatch E hs i.down ≫ ·) ea'.symm).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalAction E hq hN ζ hζ) es.symm).trans
      (Category.assoc _ _ _))))))))))

omit [IsNoetherianRing R] in
/-- Shift data for `u ζ`, `ζ ∈ μ_N`. -/
theorem ShiftData.mul_root (hs : ShiftData E u) (ζ : R) (hζ : ζ ^ N = 1) :
    ShiftData E (u * ζ) where
  coeff i := by
    rw [hs.coeff i, ζA, ζA, map_mul, mul_pow, ← map_pow ((algebraMap R _)) ζ, hζ, map_one,
      mul_one]
  mult := hs.mult

/-- **Uniqueness up to `μ_N`**: the lifts for the shift roots `u` and `u ζ` differ exactly by
the geometric action of `ζ`. -/
theorem globalShift_choice (hs : ShiftData E u) (ζ : R) (hζ : ζ ^ N = 1) :
    globalAction E hq hN ζ hζ ≫ globalShift E hq hN hs =
      globalShift E hq hN (hs.mul_root E ζ hζ) :=
  (E.toRootChainData.formalGlueData hq hI hN).hom_ext fun i => by
    have ea := ι_globalAction E hq hN ζ hζ i
    have es := ι_globalShift E hq hN hs i
    have es' := ι_globalShift E hq hN (hs.mul_root E ζ hζ) i
    have e3 : patchAction E ζ hζ i.down ≫ shiftPatch E hs i.down =
        shiftPatch E (hs.mul_root E ζ hζ) i.down :=
      (formalBaseLift_comp (J R I q) (J R I q) (J R I q) (RingHom.id _) (RingHom.id _)
          (IsAdicHom.id _) (IsAdicHom.id _) (ζA u) (ζA ζ) (hs.coeff i.down) _).trans
        (FormalSpectrum.locallyRingedSpaceMap_congr _ _ _ _ _ _
          (baseLift_congr (RingHom.id_comp _) (by simp only [RingHom.id_apply, ζA, map_mul]) _ _))
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ globalShift E hq hN hs) ea).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (patchAction E ζ hζ i.down ≫ ·) es).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (E.toRootChainData.formalGlueData hq hI hN).ι ⟨i.down + 1⟩) e3).trans
      es'.symm)))))

/-! ### The actual cusp root cover -/

section Cusp

open GateARootChainCuspCoeff GateANodeCuspRoot GateANodeCuspRootShift

variable (R I q) (hI : I.FG) (hq : q ∈ I) (hN : 0 < N)

/-- Shift data for the actual cusp root cover, for any `u` with `u^N = -1`. -/
theorem cuspShiftData (hu : u ^ N = -1) :
    ShiftData (cuspRootChainData R I q hI hq hN) u where
  coeff i := by
    change (RingHom.id _) (nodeCoeff R I q hq hN (i + 1)) = ζA u ^ N * nodeCoeff R I q hq hN i
    rw [RingHom.id_apply, nodeCoeff_succ, ζA, ← map_pow, hu, map_neg, map_one]
    ring
  mult _ := rfl

/-- **The glued chain-shift lift on the actual cusp root cover** (`u^N = -1`). -/
def cuspGlobalShift (hu : u ^ N = -1) :
    (cuspRootChainCover R I q hI hq hN).toLocallyRingedSpace ⟶
      (cuspRootChainCover R I q hI hq hN).toLocallyRingedSpace :=
  globalShift (cuspRootChainData R I q hI hq hN) hq hN (cuspShiftData R I q hI hq hN hu)

theorem cuspGlobalShift_action (hu : u ^ N = -1) (ζ : R) (hζ : ζ ^ N = 1) :
    cuspGlobalAction R I q hI hq hN ζ hζ ≫ cuspGlobalShift R I q hI hq hN hu =
      cuspGlobalShift R I q hI hq hN hu ≫ cuspGlobalAction R I q hI hq hN ζ hζ :=
  globalShift_action _ hq hN _ ζ hζ

theorem cuspGlobalShift_choice (hu : u ^ N = -1) (ζ : R) (hζ : ζ ^ N = 1) :
    cuspGlobalAction R I q hI hq hN ζ hζ ≫ cuspGlobalShift R I q hI hq hN hu =
      cuspGlobalShift R I q hI hq hN
        (by rw [mul_pow, hu, hζ, mul_one] : (u * ζ) ^ N = -1) :=
  globalShift_choice _ hq hN _ ζ hζ

end Cusp

end Iut.SourceFaithful.GateAGluedShift

#print axioms Iut.SourceFaithful.GateAGluedShift.globalShift
#print axioms Iut.SourceFaithful.GateAGluedShift.globalShift_over
#print axioms Iut.SourceFaithful.GateAGluedShift.globalShift_action
#print axioms Iut.SourceFaithful.GateAGluedShift.globalShift_choice
#print axioms Iut.SourceFaithful.GateAGluedShift.cuspGlobalShift_choice
