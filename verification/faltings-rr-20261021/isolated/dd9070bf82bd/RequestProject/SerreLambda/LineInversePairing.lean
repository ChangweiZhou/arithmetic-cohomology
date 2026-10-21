/- Private accepted-source import compatibility cut; declaration bodies unchanged. Source-only pending a source-bound receipt. -/
module

public import RequestProject.SerreLambda.ArithmeticSerreTarget

/-! A natural, genuine section pairing constructs the inverse-line comparison
by evaluating on the original frame generators. Local bijectivity is checked
on an actual covering refinement; no comparison isomorphism is an input. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.Curves

namespace ArithCoh.SerreLambda

variable {X : Scheme.{0}} (L Q : X.Modules)

/-- An actual sectionwise bilinear pairing, natural for the original sheaf
restriction maps. This is data before cohomology or determinant lines. -/
structure LineSectionPairing where
  app : ∀ W : X.Opens, Γ(L, W) →ₗ[Γ(X, W)] Γ(Q, W) →ₗ[Γ(X, W)] Γ(X, W)
  res : ∀ (W W' : X.Opens) (h : W' ≤ W) (s : Γ(L, W)) (t : Γ(Q, W)),
    resO h (app W s t) = app W' (moduleRes L h s) (moduleRes Q h t)

variable {L Q} (b : LineSectionPairing L Q) {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleTrivialOn L (U i))

/-- The original positive-line frame generator on a subopen. -/
def inversePairingGenerator (i : ι) (W : X.Opens) (hW : W ≤ U i) : Γ(L, W) :=
  ((A i).e W hW).symm 1

theorem inversePairingGenerator_res (i : ι) (W W' : X.Opens)
    (hW : W ≤ U i) (h : W' ≤ W) :
    moduleRes L h (inversePairingGenerator U A i W hW) =
      inversePairingGenerator U A i W' (h.trans hW) := by
  exact (ModuleTrivialOn.symm_res (A i) W W' hW h 1).trans
    (congrArg ((A i).e W' (h.trans hW)).symm (map_one (resO h)))

/-- The positive generators transform by the inverse coordinate transition,
which is precisely the cocycle used by the actual inverse line. -/
theorem inversePairingGenerator_change (i j : ι) (W : X.Opens)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    inversePairingGenerator U A i W hi =
      lineTransition (A j) (A i) W hj hi • inversePairingGenerator U A j W hj := by
  apply ((A j).e W hj).injective
  rw [map_smul]
  simp only [inversePairingGenerator, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rfl

/-- Evaluation on the original positive generators gives compatible inverse
chart coordinates on every open. -/
def pairingToInverseSection (W : X.Opens) :
    Γ(Q, W) →ₗ[Γ(X, W)] ChartSec U (inverseLineFrameCocycle U A) W where
  toFun q := ⟨fun i => b.app (W ⊓ U i)
    (inversePairingGenerator U A i _ inf_le_right) (moduleRes Q inf_le_left q), by
      intro i j
      change resO _ (b.app _ _ _) = resO _ _ * resO _ (b.app _ _ _)
      rw [b.res, b.res, inversePairingGenerator_res, inversePairingGenerator_res]
      simp only [moduleRes_comp]
      change b.app (W ⊓ (U i ⊓ U j)) _ _ =
        resO _ (lineTransition (A j) (A i) (U i ⊓ U j) inf_le_right inf_le_left) * _
      rw [lineTransition_res, inversePairingGenerator_change U A i j _
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]⟩
  map_add' q r := by
    apply ChartSec.ext'
    intro i
    change b.app _ _ (moduleRes Q _ (q + r)) = _
    rw [map_add, map_add]
    rfl
  map_smul' r q := by
    apply ChartSec.ext'
    intro i
    change b.app _ _ (moduleRes Q _ (r • q)) = _
    rw [moduleRes_smul, map_smul]
    rfl

theorem pairingToInverseSection_res (W W' : X.Opens) (h : W' ≤ W) (q : Γ(Q, W)) :
    chartRes h (pairingToInverseSection b U A W q) =
      pairingToInverseSection b U A W' (moduleRes Q h q) := by
  apply ChartSec.ext'
  intro i
  change resO _ (b.app _ _ _) = b.app _ _ _
  rw [b.res, inversePairingGenerator_res]
  simp only [moduleRes_comp]

/-- The map into the genuine chart-glued inverse line, constructed entirely
from the original pairing and positive-line frames. -/
def pairingToInverseHom : Q ⟶ lineInverseOfFrames U A :=
  ⟨{ app := fun W => ModuleCat.ofHom (pairingToInverseSection b U A W.unop)
     naturality := fun {W W'} h => by
       ext q
       exact (pairingToInverseSection_res b U A W.unop W'.unop h.unop.le q).symm }⟩

/-- The comparison's local coordinate is exactly contraction with the
original frame generator, rather than a unit multiple of contraction. -/
theorem pairingToInverseHom_coordinates (i : ι) (W : X.Opens)
    (hW : W ≤ U i) (q : Γ(Q, W)) :
    chartSections (inverseLineFrameCocycle U A) i hW
      ((pairingToInverseHom b U A).app W q) =
        b.app W (inversePairingGenerator U A i W hW) q := by
  change resO (le_inf le_rfl hW) (b.app (W ⊓ U i)
    (inversePairingGenerator U A i _ inf_le_right) (moduleRes Q inf_le_left q)) = _
  rw [b.res, inversePairingGenerator_res, moduleRes_comp, moduleRes_refl]

/-- Proved local perfectness on a genuine covering refinement makes the
constructed comparison an isomorphism. Only contractions are hypotheses. -/
theorem pairingToInverseHom_isIso {κ : Type} (V : κ → X.Opens)
    (hV : (⨆ k, V k) = ⊤) (idx : κ → ι) (hVU : ∀ k, V k ≤ U (idx k))
    (hb : ∀ k (W : X.Opens) (hW : W ≤ V k),
      Function.Bijective (b.app W
        (inversePairingGenerator U A (idx k) W (hW.trans (hVU k))))) :
    IsIso (pairingToInverseHom b U A) := by
  apply sheafMap_isIso_of_cover V hV
  intro k W hW
  have hc := (chartSections (inverseLineFrameCocycle U A) (idx k)
    (hW.trans (hVU k))).bijective
  apply (hc.of_comp_iff' ((pairingToInverseHom b U A).val.app (op W))).mp
  have he : (chartSections (inverseLineFrameCocycle U A) (idx k)
      (hW.trans (hVU k))) ∘ ((pairingToInverseHom b U A).val.app (op W)) =
      b.app W (inversePairingGenerator U A (idx k) W (hW.trans (hVU k))) := by
    funext q
    exact pairingToInverseHom_coordinates b U A (idx k) W (hW.trans (hVU k)) q
  rw [he]
  exact hb k W hW

variable (L) (hL : LocallyRankOne L)

/-- Specialization to the existing `lineInverse`, retaining its original
chosen frames instead of replacing it by an abstract dual sheaf. -/
def pairingToLineInverseHom (b : LineSectionPairing L Q) : Q ⟶ lineInverse L hL :=
  pairingToInverseHom b (lineInverseCover L hL) (lineInverseOriginalCoordinates L hL)

end ArithCoh.SerreLambda
