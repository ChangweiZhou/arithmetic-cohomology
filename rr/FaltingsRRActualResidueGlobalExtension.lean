import FaltingsRRActualLocalResidueTraceDual
import FaltingsRRActualResidueGlobalLattice

/-! Actual global residue sections extend a chosen local residue frame after
multiplication by a power of its ORIGINAL principal-open denominator.
Immediate consumer: localization of the literal native residue-H0 image,
then SAME original trace-dual lattice and its finite determinant norm. -/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Private use of the existing chart-section extension theorem. Appending
the SAME requested frame makes its exact coordinates part of the atlas. -/
private theorem globalFrame_power {X : Scheme.{0}} [IsAffine X]
    (F : X.Modules) (hF : LocallyRankOne F) (s : Γ(X,⊤))
    (β : ModuleTrivialOn F (X.basicOpen s)) :
    ∃ (n : ℕ) (w : Γ(F,⊤)),
      β.e (X.basicOpen s) le_rfl
        (F.presheaf.map (homOfLE (le_top : X.basicOpen s ≤ ⊤)).op w) =
      resO (X.basicOpen_le s) (s ^ n) := by
  classical
  let a := affineCommonFrames F F hF hF
  letI : Fintype a.ι := a.fintype
  let V : Option a.ι → X.Opens := fun i => i.elim (X.basicOpen s) a.U
  let A : ∀ i, ModuleTrivialOn F (V i) := fun i =>
    match i with
    | none => β
    | some j => a.A j
  have hcov : (⨆ i, V i) = ⊤ := by
    apply top_unique
    intro x hx
    have hx' : x ∈ ⨆ i, a.U i := a.cover.symm ▸ hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx'
    exact Opens.mem_iSup.mpr ⟨some i,hi⟩
  have hVa : ∀ i, IsAffineOpen (V i) := by
    intro i
    cases i with
    | none => exact (isAffineOpen_top X).basicOpen s
    | some j => exact a.affine j
  have hVc (i) := (hVa i).isCompact
  have hVq (i) : IsQuasiSeparated (V i).1 := IsQuasiSeparated.of_quasiSeparatedSpace _
  have hVV (i j) : IsCompact (V i ⊓ V j).1 :=
    (hVc i).inter_of_isOpen (hVc j) (V i).2 (V j).2
  let κ := lineFrameCocycle V A
  let e := lineFrameIso V A hcov
  obtain ⟨n,x,hx⟩ := chartLoc_surj κ s none le_rfl hVc hVq hVV (1 : Γ(X,X.basicOpen s))
  refine ⟨n,e.hom.app ⊤ x,?_⟩
  have hnat := PresheafOfModules.naturality_apply e.hom.val
    (homOfLE (le_top : X.basicOpen s ≤ ⊤)).op x
  change β.e (X.basicOpen s) le_rfl
    (F.val.map (homOfLE (le_top : X.basicOpen s ≤ ⊤)).op (e.hom.val.app (op ⊤) x)) = _
  rw [←hnat]
  change (A none).e (X.basicOpen s) le_rfl
    ((lineFrameMap V A hcov).app (X.basicOpen s) (chartRes (le_top : X.basicOpen s ≤ ⊤) x)) = _
  rw [lineFrameMap_coordinates]
  have hcoord : chartSections κ none le_rfl (chartRes (le_top : X.basicOpen s ≤ ⊤) x) =
      chartLoc κ s none le_rfl x := by
    change resO _ (resO _ (x.1 none)) = resO _ (x.1 none)
    rw [resO_resO]
  change chartSections κ none le_rfl (chartRes (le_top : X.basicOpen s ≤ ⊤) x) = _
  rw [hcoord,hx,mul_one]

private theorem globalFrame_power_subopen {X : Scheme.{0}} [IsAffine X]
    (F : X.Modules) (hF : LocallyRankOne F) (T : X.Opens)
    (β : ModuleTrivialOn F T) (U : X.Opens) (s : Γ(X,⊤))
    (hpre : U = X.basicOpen s) (hU : U ≤ T) :
    ∃ (n : ℕ) (w : Γ(F,⊤)),
      β.e U hU (F.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op w) =
        resO (le_top : U ≤ ⊤) (s ^ n) := by
  subst U
  exact globalFrame_power F hF s (β.mono hU)

open NumberField
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Exact SAME-frame extension for a line on an ORIGINAL arithmetic
horizontal Cartier divisor. The residue specialization below and the actual
finite norm-coordinate receiver consume this certificate directly. -/
def actualHorizontalLine_globalFramePowerOn (F : E.D.Modules) (hF : LocallyRankOne F)
    (T : E.D.Opens) (β : ModuleTrivialOn F T) (U : E.D.Opens) (s : Γ(E.D,⊤))
    (hpre : U = E.D.basicOpen s) (hU : U ≤ T) :=
  globalFrame_power_subopen F hF T β U s hpre hU

/-- The literal original residue-line frame on E.D(s) is the restriction of
an actual GLOBAL section after multiplication by a power of SAME original s.
No chart-section carrier or extension premise is supplied. -/
def actualHorizontalResidue_globalFramePower (k : actualResidueFrameIndex C)
    (s : Γ(E.D,⊤)) (hU : E.D.basicOpen s ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
  globalFrame_power (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueRestriction_locallyRankOne C E) s
    ((actualHorizontalResidueRestrictionCoordinates C E k).mono hU)

/-- SAME extension formula on a literal original geometric open identified
with D(s), retaining the exact original restriction map and frame coordinate. -/
def actualHorizontalResidue_globalFramePowerOn (k : actualResidueFrameIndex C)
    (U : E.D.Opens) (s : Γ(E.D,⊤)) (hpre : U = E.D.basicOpen s)
    (hU : U ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
  actualHorizontalLine_globalFramePowerOn C E (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueRestriction_locallyRankOne C E) _
    (actualHorizontalResidueRestrictionCoordinates C E k) U s hpre hU

end ArithCoh.Faltings.RiemannRochConstruction
