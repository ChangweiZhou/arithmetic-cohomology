import ActualOriginalAllLogDiagramVerticesLogImages
import Iut.AutHolomorphic.CAF

/-!
# The field output of an actual archimedean post-log-link

The input is an Aut-holomorphic homeomorphism of the ORIGINAL selected
completions, not a field isomorphism. Conjugation of the reconstructed scalar
self-maps produces the field map. Thus the map and the chosen source arrow
are linked by a proved formula, rather than chosen independently.

This constructs the archimedean component of FieldInterpretation. It neither
constructs the finite components nor asserts existence of the chosen source
post-link. The original nonlinear logarithm and its partial domains are not
replaced by this reconstructed field map.

DRAFT: pending the root's serialized compiler check.
-/
noncomputable section
universe u

namespace Iut.SourceFaithful.LocalAllLogArchPostLink

open NumberField
open Iut.AutHol
open ActualInitialThetaWeightedArch
open ActualOriginalAllLogDiagramVerticesNative
open ActualOriginalAllLogDiagramVerticesPackets
open ActualOriginalAllLogDiagramVerticesLogImages

section Reconstruction

variable {K K' : Type*} [Field K] [TopologicalSpace K]
  [Field K'] [TopologicalSpace K']
  (κ : CAFIso K) (κ' : CAFIso K') (post : K ≃ₜ K')
  (hpost : IsIso (cafStr κ) (cafStr κ') post)

/-- The complex coefficient map is reconstructed by conjugating scalar
self-maps with the SAME given Aut-holomorphic arrow. It is not `post` itself;
the latter can include a change of origin and affine coordinate. -/
def complexFieldMap : ℂ ≃+* ℂ :=
  ((recEquiv (isIso_cafStr κ) (0 : K)).symm.trans
    (transportEquiv hpost (0 : K))).trans
      (recEquiv (isIso_cafStr κ') (post 0))

theorem complexFieldMap_continuous : Continuous (complexFieldMap κ κ' post hpost) :=
  (recEquiv_continuous (isIso_cafStr κ')).comp
    ((transportEquiv_continuous hpost (0 : K)).comp
      (recEquiv_symm_continuous (isIso_cafStr κ)))

/-- Real scalar compatibility is derived from the reconstructed continuous
field map; it is not an input on the source homeomorphism. -/
def complexFieldAlgMap : ℂ ≃ₐ[ℝ] ℂ where
  __ := complexFieldMap κ κ' post hpost
  commutes' r := by
    change (complexFieldMap κ κ' post hpost : ℂ →+* ℂ) (r : ℂ) = (r : ℂ)
    rcases Complex.ringHom_eq_id_or_conj_of_continuous
      (f := (complexFieldMap κ κ' post hpost).toRingHom)
      (complexFieldMap_continuous κ κ' post hpost) with h | h
    · exact congrArg (fun f : ℂ →+* ℂ => f (r : ℂ)) h
    · exact (congrArg (fun f : ℂ →+* ℂ => f (r : ℂ)) h).trans (Complex.conj_ofReal r)

/-- The reconstructed map on the actual two field carriers. -/
def nativeFieldMap : K ≃+* K' :=
  κ.toRingEquiv.trans ((complexFieldMap κ κ' post hpost).trans κ'.toRingEquiv.symm)

/-- Exact SAME-arrow binding: the reconstructed target scalar is conjugation
of multiplication by the original scalar with the given source arrow. -/
theorem nativeFieldMap_conjugation (x : K) :
    ((recEquiv (isIso_cafStr κ') (post 0)).symm
      (κ'.toRingEquiv (nativeFieldMap κ κ' post hpost x))).val =
      fun y => post (x * post.symm y) := by
  have he :
      (recEquiv (isIso_cafStr κ') (post 0)).symm
        (κ'.toRingEquiv (nativeFieldMap κ κ' post hpost x)) =
      transportEquiv hpost (0 : K) (tautEquiv κ x) := by
    apply (recEquiv (isIso_cafStr κ') (post 0)).injective
    simp only [nativeFieldMap, complexFieldMap, tautEquiv, RingEquiv.trans_apply,
      RingEquiv.apply_symm_apply]
  rw [he, transportEquiv_val, tautEquiv_val]
  rfl

/-- Norm rigidity for the reconstructed real-algebra coefficient map. -/
theorem complexFieldAlgMap_norm (z : ℂ) :
    ‖complexFieldAlgMap κ κ' post hpost z‖ = ‖z‖ := by
  rcases Complex.real_algHom_eq_id_or_conj
    (complexFieldAlgMap κ κ' post hpost).toAlgHom with h | h
  · exact congrArg norm (AlgHom.congr_fun h z)
  · exact (congrArg norm (AlgHom.congr_fun h z)).trans (RCLike.norm_conj z)

end Reconstruction

/-- The original selected completion, with its genuine complex chart.
The carrier and field operations are the existing completion's own ones. -/
def nativeCAF (D : Iut.InitialThetaData.{u}) (v : InfinitePlace D.Kt) :
    CAFIso v.Completion where
  toRingEquiv := chart D v
  continuous_toFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (all_complex D v)).continuous
  continuous_invFun :=
    (InfinitePlace.Completion.isometryEquivComplexOfIsComplex (all_complex D v)).symm.continuous

section Source

variable (h27 : AffOrbicurve.CanLift27.{u}) (S : Vertex h27) (j : Stages h27 S)
  (C : PredecessorCapsule h27 S j) (a : Labels S.initial j)
  (w : InfinitePlace (Field h27 S))

local instance successorRealAlgebra : Algebra ℝ (S.initial.V.sectInf w).Completion :=
  realAlgebra S.initial _
local instance predecessorRealAlgebra :
    Algebra ℝ ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion :=
  realAlgebra (C.predecessor a).initial _

variable (post : ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion ≃ₜ
    (S.initial.V.sectInf w).Completion)
  (hpost : IsIso
    (cafStr (nativeCAF (C.predecessor a).initial
      ((C.predecessor a).initial.V.sectInf (C.archPlace a w))))
    (cafStr (nativeCAF S.initial (S.initial.V.sectInf w))) post)

/-- The exact archInterpretation type, now DERIVED from the original
predecessor-to-successor Aut-holomorphic post-arrow by reconstruction and inversion. -/
def archInterpretation : (S.initial.V.sectInf w).Completion ≃ₐ[ℝ]
    ((C.predecessor a).initial.V.sectInf (C.archPlace a w)).Completion :=
  (chartReal S.initial _).trans
    ((complexFieldAlgMap
      (nativeCAF (C.predecessor a).initial
        ((C.predecessor a).initial.V.sectInf (C.archPlace a w)))
      (nativeCAF S.initial (S.initial.V.sectInf w)) post hpost).symm.trans
      (chartReal (C.predecessor a).initial _).symm)

@[simp] theorem archInterpretation_value (x : (S.initial.V.sectInf w).Completion) :
    archInterpretation h27 S j C a w post hpost x =
      (nativeFieldMap
        (nativeCAF (C.predecessor a).initial
          ((C.predecessor a).initial.V.sectInf (C.archPlace a w)))
        (nativeCAF S.initial (S.initial.V.sectInf w)) post hpost).symm x := rfl

/-- The actual completion norms agree, without a metric-preservation premise
on the source post-arrow. This does not assert Ind3 surjectivity. -/
theorem archInterpretation_norm (x : (S.initial.V.sectInf w).Completion) :
    ‖archInterpretation h27 S j C a w post hpost x‖ = ‖x‖ := by
  rw [← chart_norm (C.predecessor a).initial
    ((C.predecessor a).initial.V.sectInf (C.archPlace a w))]
  simp only [archInterpretation, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
  have hn := complexFieldAlgMap_norm
    (nativeCAF (C.predecessor a).initial
      ((C.predecessor a).initial.V.sectInf (C.archPlace a w)))
    (nativeCAF S.initial (S.initial.V.sectInf w)) post hpost
    ((complexFieldAlgMap
      (nativeCAF (C.predecessor a).initial
        ((C.predecessor a).initial.V.sectInf (C.archPlace a w)))
      (nativeCAF S.initial (S.initial.V.sectInf w)) post hpost).symm
      (chartReal S.initial (S.initial.V.sectInf w) x))
  rw [AlgEquiv.apply_symm_apply] at hn
  exact hn.symm.trans (chart_norm S.initial (S.initial.V.sectInf w) x)

end Source

end Iut.SourceFaithful.LocalAllLogArchPostLink

#print axioms Iut.SourceFaithful.LocalAllLogArchPostLink.complexFieldMap
#print axioms Iut.SourceFaithful.LocalAllLogArchPostLink.complexFieldAlgMap
#print axioms Iut.SourceFaithful.LocalAllLogArchPostLink.nativeFieldMap_conjugation
#print axioms Iut.SourceFaithful.LocalAllLogArchPostLink.nativeCAF
#print axioms Iut.SourceFaithful.LocalAllLogArchPostLink.archInterpretation
#print axioms Iut.SourceFaithful.LocalAllLogArchPostLink.archInterpretation_norm
