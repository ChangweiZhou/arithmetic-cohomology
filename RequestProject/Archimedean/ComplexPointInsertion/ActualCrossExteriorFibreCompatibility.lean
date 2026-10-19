import RequestProject.Archimedean.ComplexPointInsertion.ActualCrossFibreCompatibility

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.DRR.Divisor
open ArithCoh.FiniteHermitian
open scoped TensorProduct
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualCrossExteriorFibreCompatibility

/-- Degree-one naturality with both degree casts retained explicitly. -/
theorem degreeOneTransport_natural
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {n m : ℕ} (hn : n = 1) (hm : m = 1) (h : n = m)
    (e : V ≃ₗ[ℂ] W) (x : ⋀[ℂ]^n V) :
    (show (⋀[ℂ]^m W) ≃ₗ[ℂ] W from by rw [hm]; exact exteriorPower.oneEquiv ℂ W)
        (exteriorDegreeCongr W h (exteriorMapEquiv n e x)) =
      e ((show (⋀[ℂ]^n V) ≃ₗ[ℂ] V from by rw [hn]; exact exteriorPower.oneEquiv ℂ V) x) := by
  subst n
  subst m
  change exteriorPower.oneEquiv ℂ W (exteriorPower.map 1 e.toLinearMap x) =
    e (exteriorPower.oneEquiv ℂ V x)
  exact LinearMap.congr_fun (exteriorPower.oneEquiv_naturality e.toLinearMap) x

/-- The first exterior identification is natural for the actual rank-one map. -/
theorem rankOneTransport_natural
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (hV : Module.finrank ℂ V = 1) (hW : Module.finrank ℂ W = 1)
    (x : TopExterior V) :
    topExteriorRankOneEquiv W hW (topExteriorTransport e x) =
      e (topExteriorRankOneEquiv V hV x) :=
  degreeOneTransport_natural hV hW e.finrank_eq e x

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology (complexFibre C σ)) AddCommGrpCat.{0})]
  (p q : ComplexRationalPoint C σ) (hne : p ≠ q) (N : (complexFibre C σ).Modules)

/-- The exterior quotient-to-fibre identification preserves the original cross map. -/
theorem crossExterior_fibre
    (hN : LocallyRankOne N) (hMq : LocallyRankOne (PointPair.middle C σ q N))
    (u : TopExterior (pointH C σ (PointPair.Q1 C σ p q N) 0)) :
    pointQuotientDetFibreEquiv C σ p N hN
        (topExteriorTransport (ActualQuotientExteriorSwap.crossH0 C σ p q hne N) u) =
      ActualCrossFibreCompatibility.fibreCrossMap C σ p q N
        (pointQuotientDetFibreEquiv C σ p (PointPair.middle C σ q N) hMq u) := by
  have H := rankOneTransport_natural
    (V := pointH C σ (PointPair.Q1 C σ p q N) 0)
    (W := pointH C σ (PointPair.Q2 C σ p N) 0)
    (ActualQuotientExteriorSwap.crossH0 C σ p q hne N)
    (supportedH0PointFibre_finrank_one (complexFibreMap C σ) p.val p.property
      (PointPair.middle C σ q N) hMq)
    (supportedH0PointFibre_finrank_one (complexFibreMap C σ) p.val p.property N hN) u
  exact (congrArg (pointQuotientH0FibreEquiv C σ p N) H).trans
    (ActualCrossFibreCompatibility.crossH0_fibre C σ p q hne N _)

end ArithCoh.Archimedean.ComplexPointInsertion.ActualCrossExteriorFibreCompatibility
