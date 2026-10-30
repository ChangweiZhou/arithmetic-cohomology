import FaltingsRRActualGlobalIso
import FaltingsRRActualGlobalFrameTransport

/-! Exact local normalization of the genuine frame-glued sheaf map.
This is required to compare original adjunction/Cartier residues in
Deligne (7.5)/(1.3) and the Faltings Archimedean residue pairing. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.Jorgenson.OmegaAdjKaehler
variable {X : Scheme} {I : Type} (U : I → X.Opens)

lemma chartSections_transport (g h : ChartCocycle U) (e : g = h)
    (i : I) (W : X.Opens) (hi : W ≤ U i) (s : ChartSec U g W) :
    chartSections h i hi ((eqToIso (congrArg (fun k => chartModule U k) e)).hom.app W s) =
      chartSections g i hi s := by
  cases e
  rfl

lemma lineFrameIso_hom_coordinates {F : X.Modules} (A : ∀ i, ModuleTrivialOn F (U i))
    (hU : (⨆ i, U i) = ⊤) (i : I) (W : X.Opens) (hi : W ≤ U i)
    (s : ChartSec U (lineFrameCocycle U A) W) :
    (A i).e W hi ((lineFrameIso U A hU).hom.app W s) =
      chartSections (lineFrameCocycle U A) i hi s :=
  lineFrameMap_coordinates U A hU i W hi s

/-- The actual glued comparison preserves the given coordinate maps
exactly, rather than merely defining an isomorphism up to a scalar. -/
theorem lineFrameComparison_coordinates {F G : X.Modules}
    (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
    (hU : (⨆ i, U i) = ⊤) (hC : lineFrameCocycle U A = lineFrameCocycle U B)
    (i : I) (W : X.Opens) (hi : W ≤ U i) (s : Γ(F, W)) :
    (B i).e W hi
      (((lineFrameIso U A hU).symm ≪≫
        eqToIso (congrArg (fun k => chartModule U k) hC) ≪≫ lineFrameIso U B hU).hom.app W s) =
      (A i).e W hi s := by
  change (B i).e W hi ((lineFrameIso U B hU).hom.app W
    ((eqToIso (congrArg (fun k => chartModule U k) hC)).hom.app W
      ((lineFrameIso U A hU).inv.app W s))) = _
  rw [lineFrameIso_hom_coordinates, chartSections_transport U _ _ hC]
  have h := lineFrameIso_hom_coordinates U A hU i W hi ((lineFrameIso U A hU).inv.app W s)
  have he : (lineFrameIso U A hU).hom.app W ((lineFrameIso U A hU).inv.app W s) = s := by
    change ((lineFrameIso U A hU).inv ≫ (lineFrameIso U A hU).hom).app W s = s
    rw [Iso.inv_hom_id]
    rfl
  rw [he] at h
  exact h.symm

lemma frame_eq_of_coordinates {F : X.Modules} {V : X.Opens}
    (D D' : ModuleTrivialOn F V)
    (h : ∀ (W : X.Opens) (hW : W ≤ V) (s : Γ(F, W)), D.e W hW s = D'.e W hW s) : D = D' := by
  cases D with
  | mk d hd =>
    cases D' with
    | mk d' hd' =>
      have he : d = d' := by
        funext W hW
        apply LinearEquiv.ext
        intro s
        exact h W hW s
      cases he
      rfl

/-- Equal actual transitions against a covering family determine the
coordinates on every open; cancellation uses the genuine inverse transition. -/
theorem frames_coordinates_eq_of_transitions {F : X.Modules}
    (A : ∀ i, ModuleTrivialOn F (U i)) (hU : (⨆ i, U i) = ⊤)
    {V : X.Opens} (D D' : ModuleTrivialOn F V)
    (ht : ∀ (i : I) (Z : X.Opens) (hi : Z ≤ U i) (hV : Z ≤ V),
      lineTransition (A i) D Z hi hV = lineTransition (A i) D' Z hi hV)
    (W : X.Opens) (hW : W ≤ V) (s : Γ(F, W)) : D.e W hW s = D'.e W hW s := by
  refine TopCat.Sheaf.eq_of_locally_eq' X.sheaf (fun i => W ⊓ U i) W
    (fun _ => homOfLE inf_le_left) (chartMap_cover U hU W) _ _ (fun i => ?_)
  change resO inf_le_left (D.e W hW s) = resO inf_le_left (D'.e W hW s)
  rw [← D.res W (W ⊓ U i) hW inf_le_left, ← D'.res W (W ⊓ U i) hW inf_le_left]
  let z := F.presheaf.map (homOfLE (show W ⊓ U i ≤ W from inf_le_left)).op s
  have hn := (lineTransition_apply (A i) D (W ⊓ U i) inf_le_right (inf_le_left.trans hW) z).symm.trans
    (lineTransition_apply (A i) D' (W ⊓ U i) inf_le_right (inf_le_left.trans hW) z)
  rw [ht i (W ⊓ U i) inf_le_right (inf_le_left.trans hW)] at hn
  have hu := lineTransition_mul_reverse D' (A i) (W ⊓ U i) (inf_le_left.trans hW) inf_le_right
  have he := congrArg (fun r => lineTransition D' (A i) (W ⊓ U i)
    (inf_le_left.trans hW) inf_le_right * r) hn
  simpa only [← mul_assoc, hu, one_mul] using he

/-- The same glued comparison has its exact normalization in any additional
pair of actual frames whose transitions match the covering frames. -/
theorem lineFrameComparison_other_coordinates {F G : X.Modules}
    (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
    (hU : (⨆ i, U i) = ⊤) (hC : lineFrameCocycle U A = lineFrameCocycle U B)
    {V : X.Opens} (D : ModuleTrivialOn F V) (E : ModuleTrivialOn G V)
    (ht : ∀ (i : I) (Z : X.Opens) (hi : Z ≤ U i) (hV : Z ≤ V),
      lineTransition (A i) D Z hi hV = lineTransition (B i) E Z hi hV)
    (W : X.Opens) (hW : W ≤ V) (s : Γ(F, W)) :
    E.e W hW
      (((lineFrameIso U A hU).symm ≪≫ eqToIso (congrArg (fun k => chartModule U k) hC) ≪≫
        lineFrameIso U B hU).hom.app W s) = D.e W hW s := by
  let e := (lineFrameIso U A hU).symm ≪≫
    eqToIso (congrArg (fun k => chartModule U k) hC) ≪≫ lineFrameIso U B hU
  have hA (i : I) : ArithCoh.Jorgenson.DeligneDualLine.transportFrame e (B i) = A i := by
    apply frame_eq_of_coordinates
    intro Z hi t
    exact lineFrameComparison_coordinates U A B hU hC i Z hi t
  have hE : ∀ (i : I) (Z : X.Opens) (hi : Z ≤ U i) (hV : Z ≤ V),
      lineTransition (A i) D Z hi hV =
        lineTransition (A i) (ArithCoh.Jorgenson.DeligneDualLine.transportFrame e E) Z hi hV := by
    intro i Z hi hV
    rw [ht i Z hi hV, ← hA i,
      ArithCoh.Jorgenson.DeligneDualLine.lineTransition_transportFrame]
  exact (frames_coordinates_eq_of_transitions U A hU D
    (ArithCoh.Jorgenson.DeligneDualLine.transportFrame e E) hE W hW s).symm

end ArithCoh.Jorgenson.OmegaAdjKaehler
