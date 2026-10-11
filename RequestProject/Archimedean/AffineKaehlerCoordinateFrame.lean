import RequestProject.Archimedean.ComplexFibrePrincipalKaehlerBasis
import RequestProject.Archimedean.RankOneCoordinateFrame
import Mathlib.RingTheory.Etale.Kaehler

/-! Genuine affine-point refinements and localization of rank-one Kähler
frames. Smoothness constructs the local basis. A nonzero point coefficient
constructs the principal shrink, and localization makes that coefficient
a unit. No coordinate frame is supplied to the final curve consumer. -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Archimedean.AffineSchemePoint
open scoped TensorProduct

namespace ArithCoh.Archimedean

/-- Making the actual differential coefficient a unit produces the literal
differential basis under the canonical formally étale comparison. -/
theorem exists_kaehlerCoordinateBasis_of_formallyEtale
    {k R A : Type*} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
    [Algebra.FormallyEtale R A]
    (b : Module.Basis (Fin 1) R (KaehlerDifferential k R)) (s : R)
    (h : IsUnit (algebraMap R A (b.repr (KaehlerDifferential.D k R s) 0))) :
    ∃ e : Module.Basis (Fin 1) A (KaehlerDifferential k A),
      e 0 = KaehlerDifferential.D k A (algebraMap R A s) := by
  obtain ⟨e, he⟩ := exists_rankOneCoordinateBasis_baseChange b
    (KaehlerDifferential.D k R s) h
  let κ := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k R A
  refine ⟨e.map κ, ?_⟩
  rw [Module.Basis.map_apply, he]
  exact (congrArg κ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k R A s).symm).trans
      (κ.apply_symm_apply _)

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Through the same genuine point, construct a principal neighborhood with
a rank-one Kähler basis from actual smoothness. -/
theorem exists_affinePoint_principalKaehlerBasis
    (hSmooth : SmoothOfRelativeDimension 1 f)
    (U : X.Opens) (hU : IsAffineOpen U) (r : AffineSchemePoint f U) :
    ∃ (a : X.presheaf.obj (Opposite.op U)),
      letI := affineSectionAlgebra f (X.basicOpen a)
      ∃ (q : AffineSchemePoint f (X.basicOpen a)),
      mapOfLE f (X.basicOpen_le a) q = r ∧
      Nonempty (Module.Basis (Fin 1) (X.presheaf.obj (Opposite.op (X.basicOpen a)))
        (KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op (X.basicOpen a))))) := by
  let x : X := (r.1 ≫ U.ι) default
  have hxU : x ∈ U := (r.1 default).property
  letI : SmoothOfRelativeDimension 1 f := hSmooth
  obtain ⟨V, hxV, e, hV⟩ :=
    Scheme.Hom.exists_basis_kaehler_of_isAffineOpen_of_smoothOfRelativeDimension f 1 x
  obtain ⟨a, haV, hxa⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hxU
  let W : X.Opens := X.basicOpen a
  have hW : IsAffineOpen W := hU.basicOpen a
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f W (r.1 ≫ U.ι)
    (by simpa only [Category.assoc] using r.2) hxa
  have hqr : mapOfLE f (X.basicOpen_le a) q = r := by
    apply Subtype.ext
    apply (cancel_mono U.ι).1
    change (mapOfLE f (X.basicOpen_le a) q).1 ≫ U.ι = r.1 ≫ U.ι
    rw [mapOfLE_comp_ι]
    exact hq
  obtain ⟨b, _⟩ := hV W haV hW
  letI := affineSectionAlgebra f W
  let τ : (KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op W))) ≃ₗ[
      X.presheaf.obj (Opposite.op W)]
      ((Scheme.Modules.presheaf f.kaehler).obj (Opposite.op W)) :=
    LinearEquiv.ofBijective (f.kaehlerToSectionsₗ W)
      (Scheme.Hom.kaehlerToSections_bijective_of_isAffineOpen f hW)
  exact ⟨a, q, hqr, ⟨b.map τ.symm⟩⟩

/-- Two nonvanishing genuine point coefficients define one actual principal
shrink on which both corresponding differentials are literal bases. -/
theorem exists_affinePoint_coordinateFrames
    (U : X.Opens) (hU : IsAffineOpen U) (r : AffineSchemePoint f U)
    (b : letI := affineSectionAlgebra f U
      Module.Basis (Fin 1) (X.presheaf.obj (Opposite.op U))
        (KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op U))))
    (s₀ s₁ : X.presheaf.obj (Opposite.op U))
    (h₀ : letI := affineSectionAlgebra f U
      sectionEvaluation f r (b.repr (KaehlerDifferential.D ℂ _ s₀) 0) ≠ 0)
    (h₁ : letI := affineSectionAlgebra f U
      sectionEvaluation f r (b.repr (KaehlerDifferential.D ℂ _ s₁) 0) ≠ 0) :
    ∃ (c : X.presheaf.obj (Opposite.op U)),
      letI := affineSectionAlgebra f (X.basicOpen c)
      ∃ (q : AffineSchemePoint f (X.basicOpen c)),
      mapOfLE f (X.basicOpen_le c) q = r ∧
      ∃ e₀ e₁ : Module.Basis (Fin 1) (X.presheaf.obj (Opposite.op (X.basicOpen c)))
        (KaehlerDifferential ℂ (X.presheaf.obj (Opposite.op (X.basicOpen c)))),
        e₀ 0 = KaehlerDifferential.D ℂ _ (affineSectionRestriction (X.basicOpen_le c) s₀) ∧
        e₁ 0 = KaehlerDifferential.D ℂ _ (affineSectionRestriction (X.basicOpen_le c) s₁) := by
  letI := affineSectionAlgebra f U
  let c₀ := b.repr (KaehlerDifferential.D ℂ _ s₀) 0
  let c₁ := b.repr (KaehlerDifferential.D ℂ _ s₁) 0
  let c := c₀ * c₁
  have hc : sectionEvaluation f r c ≠ 0 := by
    have hmul := (toAffineComplexPoint f hU r).toAlgHom.map_mul c₀ c₁
    change (toAffineComplexPoint f hU r) (c₀ * c₁) =
      (toAffineComplexPoint f hU r) c₀ * (toAffineComplexPoint f hU r) c₁ at hmul
    simp only [toAffineComplexPoint_apply] at hmul
    change sectionEvaluation f r (c₀ * c₁) ≠ 0
    rw [hmul]
    exact mul_ne_zero h₀ h₁
  have hx := (sectionEvaluation_ne_zero_iff_mem_basicOpen f r c).mp hc
  let V : X.Opens := X.basicOpen c
  letI := affineSectionAlgebra f V
  have i : V ≤ U := X.basicOpen_le c
  obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f V (r.1 ≫ U.ι)
    (by simpa only [Category.assoc] using r.2) hx
  have hqr : mapOfLE f i q = r := by
    apply Subtype.ext
    apply (cancel_mono U.ι).1
    change (mapOfLE f i q).1 ≫ U.ι = r.1 ≫ U.ι
    rw [mapOfLE_comp_ι]
    exact hq
  letI : Algebra (X.presheaf.obj (Opposite.op U)) (X.presheaf.obj (Opposite.op V)) :=
    (affineSectionRestriction i).hom.toAlgebra
  letI : IsScalarTower ℂ (X.presheaf.obj (Opposite.op U))
      (X.presheaf.obj (Opposite.op V)) :=
    IsScalarTower.of_algebraMap_eq fun t => by
      exact (congrArg (fun g => g.hom t) (affineSectionScalarMap_restrict f i)).symm
  letI : IsLocalization.Away c (X.presheaf.obj (Opposite.op V)) :=
    hU.isLocalization_basicOpen c
  letI : Algebra.FormallyEtale (X.presheaf.obj (Opposite.op U))
      (X.presheaf.obj (Opposite.op V)) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers c)
  have hu₀ : IsUnit (algebraMap (X.presheaf.obj (Opposite.op U))
      (X.presheaf.obj (Opposite.op V)) c₀) :=
    IsLocalization.Away.isUnit_of_dvd (x := c) ⟨c₁, rfl⟩
  have hu₁ : IsUnit (algebraMap (X.presheaf.obj (Opposite.op U))
      (X.presheaf.obj (Opposite.op V)) c₁) :=
    IsLocalization.Away.isUnit_of_dvd (x := c) ⟨c₀, mul_comm c₀ c₁⟩
  obtain ⟨e₀, he₀⟩ := exists_kaehlerCoordinateBasis_of_formallyEtale b s₀ hu₀
  obtain ⟨e₁, he₁⟩ := exists_kaehlerCoordinateBasis_of_formallyEtale b s₁ hu₁
  exact ⟨c, q, hqr, e₀, e₁, he₀, he₁⟩

end ArithCoh.Archimedean
