module

public import RequestProject.SerreLambda.P1S3BAugmentationTrace
public import RequestProject.SerreLambda.P1SerreAugmentationCycle

/-! The transpose of the actual P¹ augmentation is the actual geometric
evaluation cycle. This equality is proved through the original Hom-row
pairing, then on the original Laurent coefficients. No trace-square or
determinant-line equality is supplied as a hypothesis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.PN ArithCoh.PNCoh
open ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (F : (space R 1).Modules) [F.IsFinitePresentation]
  (n : ℤ) (e : F ⟶ PNTwist R 1 n)

/-- Evaluation into the original omega twist after the genuine source map. -/
def p1AugmentationEvaluationHom (V : (space R 1).Opens)
    (y : Γ(PNTwist R 1 (-((1 : ℤ) + 1) - n), V)) :
    ModuleCat.of Γ(space R 1, V) Γ(F, V) ⟶
      ModuleCat.of Γ(space R 1, V) Γ(omegaPN R 1, V) :=
  ModuleCat.ofHom ((PNTwist_mul R 1 (sub_add_cancel (-((1 : ℤ) + 1)) n) V y).comp
    (e.val.app (op V)).hom)

/-- A singleton dual twist sum evaluates by the original twist multiplication,
with its literal injection and projection cancelling exactly. -/
theorem p1SingletonTwistPairing_injection (k : ℤ) (V : (space R 1).Opens)
    (a : Fin 2) (ha : V ≤ stdOpen R 1 a)
    (y : Γ(PNTwist R 1 (k - n), V))
    (x : Γ(twistSum R 1 (fun _ : Fin 1 => n), V)) :
    twistSumSectionHomEquiv (fun _ : Fin 1 => n) k a ha
      ((twistSumι R 1 (fun _ : Fin 1 => k - n) 0).app V y) x =
        PNTwist_mul R 1 (sub_add_cancel k n) V y
          ((twistSumπ R 1 (fun _ : Fin 1 => n) 0).app V x) := by
  rw [twistSumSectionHomEquiv_apply, Fin.sum_univ_one]
  change PNTwist_mul R 1 (sub_add_cancel k n) V
    ((twistSumι R 1 (fun _ : Fin 1 => k - n) 0 ≫
      twistSumπ R 1 (fun _ : Fin 1 => k - n) 0).app V y) _ = _
  rw [twistSumι_π_self]
  rfl

/-- The explicit section transpose of the original augmentation has exactly
the Hom representative used to construct the geometric evaluation cycle. -/
theorem p1AugmentationTranspose_hom (V : (space R 1).Opens)
    (hV : IsAffineOpen V) (a : Fin 2) (ha : V ≤ stdOpen R 1 a)
    (y : Γ(PNTwist R 1 (-((1 : ℤ) + 1) - n), V)) :
    s3bAffineHomRowTermEquiv R 1 F V a ha 0
      (twistSumSectionTranspose (p1S3BAugmentationToOne R F n e)
        (-((1 : ℤ) + 1)) a ha
        ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app V y)) =
      (s3bAffineSectionResolution R 1 F V hV a ha).π.f 0 ≫
        p1AugmentationEvaluationHom R F n e V y := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change twistSumSectionHomEquiv
    (fun _ : Fin (resolutionPresentation R 1 F 0).rank =>
      -((resolutionPresentation R 1 F 0).degree : ℤ)) (-((1 : ℤ) + 1)) a ha
    (twistSumSectionTranspose (p1S3BAugmentationToOne R F n e)
      (-((1 : ℤ) + 1)) a ha
      ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app V y)) x = _
  rw [twistSumSectionHomEquiv_transpose]
  change twistSumSectionHomEquiv (fun _ : Fin 1 => n) (-((1 : ℤ) + 1)) a ha
      ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app V y)
      ((p1S3BAugmentationToOne R F n e).app V x) = _
  rw [p1SingletonTwistPairing_injection]
  change PNTwist_mul R 1 _ V y
    ((resolutionπ R 1 F 0 ≫ e ≫ twistSumι R 1 (fun _ : Fin 1 => n) 0 ≫
      twistSumπ R 1 (fun _ : Fin 1 => n) 0).app V x) = _
  rw [twistSumι_π_self, Category.comp_id]
  rw [s3bAffineSectionResolution_π_f_zero]
  rfl

/-- The original transpose is literally the section of the actual dual
term underlying the constructed geometric evaluation cycle. -/
theorem p1AugmentationTranspose_eq_cycleSection (V : (space R 1).Opens)
    (hV : IsAffineOpen V) (a : Fin 2) (ha : V ≤ stdOpen R 1 a)
    (y : Γ(PNTwist R 1 (-((1 : ℤ) + 1) - n), V)) :
    twistSumSectionTranspose (p1S3BAugmentationToOne R F n e)
        (-((1 : ℤ) + 1)) a ha
        ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app V y) =
      s3bDualCycleSection R 1 F V 0
        (p1S3BEvaluationCycle R F V hV a ha (p1AugmentationEvaluationHom R F n e V y)) := by
  apply (s3bAffineHomRowTermEquiv R 1 F V a ha 0).injective
  rw [p1AugmentationTranspose_hom, p1S3BEvaluationCycle_hom]

/-- On each standard intersection, the actual geometric evaluation cycle
has the exact transposed augmentation polynomial as its Laurent coefficient. -/
theorem p1EvaluationCycle_laurent {I : Finset (Fin 2)} (hI : I.Nonempty)
    (hV : IsAffineOpen (stdInter R 1 I)) (a : Fin 2) (ha : a ∈ I)
    (y : Γ(PNTwist R 1 (-((1 : ℤ) + 1) - n), stdInter R 1 I))
    (l : Fin (resolutionPresentation R 1 F 0).rank) :
    Λ (s3bAffineDualDegree R 1 F 0) hI
        ((twistSumπ R 1 (fun _ : Fin (resolutionPresentation R 1 F 0).rank =>
          s3bAffineDualDegree R 1 F 0) l).app _
          (s3bDualCycleSection R 1 F _ 0
            (p1S3BEvaluationCycle R F _ hV a (Finset.inf_le ha)
              (p1AugmentationEvaluationHom R F n e _ y)))) =
      toLaurentAlg (p1S3BAugmentationMatrix R F n e 0 0 l) *
        toLaurentAlg (Λ (-((1 : ℤ) + 1) - n) hI y) := by
  rw [← p1AugmentationTranspose_eq_cycleSection R F n e _ hV a (Finset.inf_le ha) y]
  refine (Λ_twistSumSectionTranspose (p1S3BAugmentationToOne R F n e)
    (-((1 : ℤ) + 1)) hI ha
    ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app _ y) l).trans ?_
  rw [Fin.sum_univ_one]
  rw [p1S3BAugmentationMatrix_zero R F n e 0 l (by decide) l.2]
  change _ * toLaurentAlg (Λ _ hI
    ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0 ≫
      twistSumπ R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app _ y)) = _
  rw [twistSumι_π_self]
  rfl

end ArithCoh.SerreLambda
