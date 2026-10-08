module

public import RequestProject.Archimedean.ComplexFibreSmoothLineCechContraction
public import RequestProject.Archimedean.ComplexFibreLineDolbeaultCohomology

/-!
# Actual Dolbeault / holomorphic sheaf-cohomology comparison in degrees zero and one

The real smooth partition and supported extension argument proves vanishing of
H¹ of the actual smooth degree-zero sheaf. The genuine short exact Dolbeault
sequence and Ext connecting map therefore identify its global cokernel with
derived H¹ of the intrinsic holomorphic line sheaf. The global complex and
open-sheaf differentials are the already proved identical maps under their
explicit top-section comparisons.

These are additive comparison maps. No algebraic/analytic GAGA comparison,
finite-dimensionality, harmonic metric, or spectral torsion is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineDolbeaultSheafCohomologyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Degree-zero Dolbeault cohomology is the actual derived degree-zero
cohomology of the intrinsic holomorphic coefficient sheaf. -/
def complexFibreLineDolbeaultH0EquivSheafH0 :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 ≃+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ :=
  (complexFibreLineDolbeaultH0IsoHolomorphic C σ hSmooth L).toLinearEquiv.toAddEquiv |>.trans
    ((complexFibreHolomorphicLineSheaf_topEquiv C σ hSmooth L).symm.toAddEquiv.trans
      (H0AddEquiv (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L) ⊤).symm)

/-- The actual connecting map on genuine global smooth one-forms. -/
def complexFibreGlobalLineConnecting (hL : LocallyRankOne L) :
    complexFibreSmoothLineOneSubmodule C σ hSmooth L →+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  (connectingSections (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL) ⊤).comp
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L).symm.toLinearMap.toAddMonoidHom

/-- The connecting map is onto because smooth degree-zero H¹ genuinely vanishes. -/
theorem complexFibreGlobalLineConnecting_surjective (hL : LocallyRankOne L) :
    Function.Surjective (complexFibreGlobalLineConnecting C σ hSmooth L hL) :=
  (connectingSections_surjective_of_H1_subsingleton
    (complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL) ⊤
    (complexFibreSmoothLineZero_H1_subsingleton C σ hSmooth L)).comp
      (complexFibreOpenLineOneTopEquiv C σ hSmooth L).symm.surjective

/-- Its kernel consists precisely of actual global dbar images. -/
theorem complexFibreGlobalLineConnecting_ker (hL : LocallyRankOne L) :
    (complexFibreGlobalLineConnecting C σ hSmooth L hL).ker =
      (complexFibreGlobalLineDbar C σ hSmooth L).toAddMonoidHom.range := by
  let S := complexFibreAdditiveDolbeaultShortComplex C σ hSmooth L
  let hS := complexFibreAdditiveDolbeault_shortExact C σ hSmooth L hL
  let e0 := complexFibreOpenLineZeroTopEquiv C σ hSmooth L
  let e1 := complexFibreOpenLineOneTopEquiv C σ hSmooth L
  have htop (s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
      e1 (complexFibreOpenLineDbar C σ hSmooth L ⊤ s) =
        complexFibreGlobalLineDbar C σ hSmooth L (e0 s) :=
    LinearMap.congr_fun (complexFibreOpenLineDbar_top C σ hSmooth L) s
  ext ω
  change connectingSections hS ⊤ (e1.symm ω) = 0 ↔
    ∃ s, complexFibreGlobalLineDbar C σ hSmooth L s = ω
  change e1.symm ω ∈ (connectingSections hS ⊤).ker ↔ _
  rw [connectingSections_ker]
  change (∃ s, complexFibreOpenLineDbar C σ hSmooth L ⊤ s = e1.symm ω) ↔ _
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨e0 s, (htop s).symm.trans ((congrArg e1 hs).trans (e1.apply_symm_apply ω))⟩
  · rintro ⟨s, hs⟩
    refine ⟨e0.symm s, e1.injective ?_⟩
    rw [htop, e0.apply_symm_apply, e1.apply_symm_apply]
    exact hs

/-- The full actual global dbar cokernel computes intrinsic holomorphic H¹. -/
def complexFibreGlobalLineCokernelEquivSheafH1 (hL : LocallyRankOne L) :
    (complexFibreSmoothLineOneSubmodule C σ hSmooth L ⧸
      (complexFibreGlobalLineDbar C σ hSmooth L).toAddMonoidHom.range) ≃+
        (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (complexFibreGlobalLineConnecting_ker C σ hSmooth L hL).symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _
        (complexFibreGlobalLineConnecting_surjective C σ hSmooth L hL))

/-- The previously constructed complex uses this same full cokernel. -/
def complexFibreLineDolbeaultCokernelAddEquiv :
    ComplexFibreLineDolbeaultH1Quotient C σ hSmooth L ≃+
      (complexFibreSmoothLineOneSubmodule C σ hSmooth L ⧸
        (complexFibreGlobalLineDbar C σ hSmooth L).toAddMonoidHom.range) := by
  unfold ComplexFibreLineDolbeaultH1Quotient
  rw [complexFibreLineDolbeaultComplex_d_zero_one]
  exact AddEquiv.refl _

/-- Genuine degree-one homology of the actual global line Dolbeault complex
is additively equivalent to derived H¹ of its intrinsic holomorphic sheaf. -/
def complexFibreLineDolbeaultH1EquivSheafH1 (hL : LocallyRankOne L) :
    (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 ≃+
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  (complexFibreLineDolbeaultH1IsoCokernel C σ hSmooth L).toLinearEquiv.toAddEquiv |>.trans
    ((complexFibreLineDolbeaultCokernelAddEquiv C σ hSmooth L).trans
      (complexFibreGlobalLineCokernelEquivSheafH1 C σ hSmooth L hL))

end ArithCoh.Archimedean
