import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalCartier
import RequestProject.Archimedean.ThetaFamily.ChosenChartPrincipalEvaluation
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Joint coordinate normalization of the actual diagonal Cartier equation

The actual principal Cartier generator and its multiplier are evaluated on
one fixed product chart. Their analyticity comes from literal localization
fractions. The coordinate difference has first-coordinate derivative one;
the diagonal generator vanishes at the center. Hence its multiplier is
nonzero there, and remains a unit on one smaller product disk.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Filter Metric
open ArithCoh.Curves
open scoped TensorProduct Topology

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p
local instance normalizationSectionAlgebra : Algebra ℂ (SectionRing C σ hSmooth p) :=
  affineSectionAlgebra (complexFibreMap C σ) (d).affineOpen
local notation "A" => SectionRing C σ hSmooth p
local notation "R" => TensorRing C σ hSmooth p
local notation "X" => tensorScheme C σ hSmooth p
local notation "π" => tensorStructure C σ hSmooth p

theorem productPoint_diagonal (z : ℂ) :
    productPoint C σ hSmooth p (z, z) =
      Spec.map (CommRingCat.ofHom (evaluation C σ hSmooth p z).toRingHom) ≫
        tensorDiagonal C σ hSmooth p := by
  have he : evaluationTensor C σ hSmooth p (z, z) =
      (evaluation C σ hSmooth p z).comp (Algebra.TensorProduct.lmul' ℂ (S := A)) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro s t
    change evaluation C σ hSmooth p z s * evaluation C σ hSmooth p z t =
      evaluation C σ hSmooth p z (s * t)
    exact (map_mul (evaluation C σ hSmooth p z) s t).symm
  rw [productPoint, tensorDiagonal, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (evaluationTensor C σ hSmooth p (z, z)).toRingHom) =
    Spec.map (CommRingCat.ofHom
      ((evaluation C σ hSmooth p z).comp (Algebra.TensorProduct.lmul' ℂ (S := A))).toRingHom)
  rw [he]

theorem productPoint_zero :
    productPoint C σ hSmooth p (0, 0) default =
      tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) := by
  rw [productPoint_diagonal, Scheme.Hom.comp_apply]
  rfl

theorem evaluationGlobal_tensorGlobalSection (w : ℂ × ℂ) (x : R) :
    evaluationGlobal C σ hSmooth p w (tensorGlobalSection C σ hSmooth p x) =
      evaluationTensor C σ hSmooth p w x := by
  simp [evaluationGlobal, tensorGlobalSection]

/-- The constructed Cartier open contains the same actual product-coordinate center. -/
theorem principalDomain_zero (a : Γ(X, ⊤))
    (ha : tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈ (X).basicOpen a) :
    (0, 0) ∈ principalDomain C σ hSmooth p a := by
  have hz : (0 : ℂ) ∈ (d).chart.target := by
    rw [← (d).map_center]
    exact (d).chart.map_source (d).mem_source
  refine ⟨⟨hz, hz⟩, ?_⟩
  change evaluationGlobal C σ hSmooth p (0, 0) a ≠ 0
  rw [← topPoint_evaluation C σ hSmooth p (0, 0) a]
  apply (AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen π
    (topPoint C σ hSmooth p (0, 0)) a).mpr
  rw [topPoint_comp, productPoint_zero]
  exact ha

/-- The literal generator vanishes at the actual diagonal center. -/
theorem principalEvaluation_cartier_zero (a : Γ(X, ⊤))
    (ha : tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈ (X).basicOpen a)
    (t : Γ(X, (X).basicOpen a))
    (hI : (tensorDiagonal C σ hSmooth p).ker.ideal ((X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) = Ideal.span {t}) :
    principalEvaluation C σ hSmooth p a (0, 0) t = 0 := by
  have hn := (principalDomain_zero C σ hSmooth p a ha).2
  have hs : tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈
      (tensorDiagonal C σ hSmooth p).ker.support :=
    (tensorDiagonal C σ hSmooth p).range_subset_ker_support ⟨_, rfl⟩
  have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := (X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) ha).mp hs
  have htI : t ∈ (tensorDiagonal C σ hSmooth p).ker.ideal ((X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) := by
    rw [hI]
    exact Ideal.subset_span (Set.mem_singleton t)
  have hnot := (Scheme.mem_zeroLocus_iff X _ _).mp hz t htI
  by_contra hne
  rw [principalEvaluation_of_ne C σ hSmooth p a (0, 0) hn] at hne
  have hm := (AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen π
    (principalPoint C σ hSmooth p a (0, 0) hn) t).mp hne
  rw [principalPoint_comp, productPoint_zero] at hm
  exact hnot hm

/-- The genuine section factorization evaluates to the original coordinate difference. -/
theorem principalEvaluation_factor (a : Γ(X, ⊤))
    (t v : Γ(X, (X).basicOpen a))
    (hv : affineSectionRestriction ((X).basicOpen_le a)
      (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) = v * t)
    (w : ℂ × ℂ) (hw : w ∈ principalDomain C σ hSmooth p a) :
    principalEvaluation C σ hSmooth p a w v *
      principalEvaluation C σ hSmooth p a w t = w.1 - w.2 := by
  rw [← principalEvaluation_mul C σ hSmooth p a w hw.2, ← hv,
    principalEvaluation_restriction C σ hSmooth p a w hw.2,
    evaluationGlobal_tensorGlobalSection]
  exact evaluationTensor_diagonalEquation C σ hSmooth p hw.1.1 hw.1.2

/-- The coordinate derivative proves the actual multiplier is nonzero at the center. -/
theorem principalEvaluation_multiplier_ne_zero (a : Γ(X, ⊤))
    (ha : tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈ (X).basicOpen a)
    (t v : Γ(X, (X).basicOpen a))
    (hI : (tensorDiagonal C σ hSmooth p).ker.ideal ((X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) = Ideal.span {t})
    (hv : affineSectionRestriction ((X).basicOpen_le a)
      (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) = v * t) :
    principalEvaluation C σ hSmooth p a (0, 0) v ≠ 0 := by
  let V : ℂ → ℂ := fun z => principalEvaluation C σ hSmooth p a (z, 0) v
  let T : ℂ → ℂ := fun z => principalEvaluation C σ hSmooth p a (z, 0) t
  have h0 := principalDomain_zero C σ hSmooth p a ha
  have hV : AnalyticAt ℂ V 0 :=
    (principalEvaluation_analyticOnNhd C σ hSmooth p a v (0, 0) h0).comp (f := fun z : ℂ => (z, 0))
      (analyticAt_id.prod analyticAt_const)
  have hT : AnalyticAt ℂ T 0 :=
    (principalEvaluation_analyticOnNhd C σ hSmooth p a t (0, 0) h0).comp (f := fun z : ℂ => (z, 0))
      (analyticAt_id.prod analyticAt_const)
  have he : (fun z : ℂ => z) =ᶠ[𝓝 0] (fun z => V z * T z) := by
    have hn := (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      ((principalDomain_isOpen C σ hSmooth p a).mem_nhds h0)
    filter_upwards [hn] with z hz
    simpa only [V, T, sub_zero] using
      (principalEvaluation_factor C σ hSmooth p a t v hv (z, 0) hz).symm
  have hd := ((hV.differentiableAt.hasDerivAt).mul
    (hT.differentiableAt.hasDerivAt)).congr_of_eventuallyEq he
  have heq := hd.unique (hasDerivAt_id (0 : ℂ))
  have hT0 : T 0 = 0 := principalEvaluation_cartier_zero C σ hSmooth p a ha t hI
  rw [hT0, mul_zero, zero_add] at heq
  intro hV0
  change V 0 = 0 at hV0
  rw [hV0, zero_mul] at heq
  exact zero_ne_one heq

/-- One fixed product disk carries the actual diagonal Cartier generator and a
constructed jointly analytic nonvanishing multiplier giving the coordinate difference. -/
theorem tensorDiagonal_exists_normalizedEquation :
    ∃ a : Γ(X, ⊤),
      tensorDiagonal C σ hSmooth p (affineCenter C σ hSmooth p) ∈ (X).basicOpen a ∧
      ∃ t : Γ(X, (X).basicOpen a),
        t ∈ nonZeroDivisors Γ(X, (X).basicOpen a) ∧
        (tensorDiagonal C σ hSmooth p).ker.ideal ((X).affineBasicOpen (U := ⟨⊤, isAffineOpen_top X⟩) a) = Ideal.span {t} ∧
        ∃ v : Γ(X, (X).basicOpen a),
          affineSectionRestriction ((X).basicOpen_le a)
            (tensorGlobalSection C σ hSmooth p (diagonalEquation C σ hSmooth p)) = v * t ∧
          ∃ ε : ℝ, 0 < ε ∧
            ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε ⊆ principalDomain C σ hSmooth p a ∧
            AnalyticOnNhd ℂ (fun w : ℂ × ℂ => principalEvaluation C σ hSmooth p a w v)
              (ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε) ∧
            AnalyticOnNhd ℂ (fun w : ℂ × ℂ => principalEvaluation C σ hSmooth p a w t)
              (ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε) ∧
            (∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
              principalEvaluation C σ hSmooth p a w v ≠ 0) ∧
            ∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
              principalEvaluation C σ hSmooth p a w v *
                principalEvaluation C σ hSmooth p a w t = w.1 - w.2 := by
  obtain ⟨a, ha, t, ht, hI, v, hv⟩ := tensorDiagonal_exists_cartierEquation C σ hSmooth p
  have h0 := principalDomain_zero C σ hSmooth p a ha
  have hv0 := principalEvaluation_multiplier_ne_zero C σ hSmooth p a ha t v hI hv
  have hc := (principalEvaluation_analyticOnNhd C σ hSmooth p a v (0, 0) h0).continuousAt
  have hn : ∀ᶠ w : ℂ × ℂ in 𝓝 (0, 0),
      w ∈ principalDomain C σ hSmooth p a ∧
        principalEvaluation C σ hSmooth p a w v ≠ 0 := by
    filter_upwards [(principalDomain_isOpen C σ hSmooth p a).mem_nhds h0,
      hc.eventually_ne hv0] with w hw hne
    exact ⟨hw, hne⟩
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff.mp hn
  have hb : ∀ w ∈ ball (0 : ℂ) ε ×ˢ ball (0 : ℂ) ε,
      w ∈ principalDomain C σ hSmooth p a ∧
        principalEvaluation C σ hSmooth p a w v ≠ 0 := by
    intro w hw
    apply hB
    simpa only [Prod.dist_eq, max_lt_iff, Set.mem_prod, mem_ball] using hw
  refine ⟨a, ha, t, ht, hI, v, hv, ε, hε, fun w hw => (hb w hw).1,
    (principalEvaluation_analyticOnNhd C σ hSmooth p a v).mono (fun w hw => (hb w hw).1),
    (principalEvaluation_analyticOnNhd C σ hSmooth p a t).mono (fun w hw => (hb w hw).1),
    fun w hw => (hb w hw).2, ?_⟩
  intro w hw
  exact principalEvaluation_factor C σ hSmooth p a t v hv w (hb w hw).1

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
