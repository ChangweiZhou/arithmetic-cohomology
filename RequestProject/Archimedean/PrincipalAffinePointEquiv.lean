module

public import RequestProject.Archimedean.AffinePointRestriction
public import RequestProject.Archimedean.SmoothAffinePointPresentation
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Genuine principal-open points and literal localization evaluation

The actual points of a scheme basic open correspond to the actual points
where the defining section evaluates nontrivially. The equivalence uses
geometric open-immersion factorization and permits empty point spaces.

For an affine ambient open, each actual section of the basic open has a
localization fraction. Its evaluation is proved to be the corresponding
quotient of actual section evaluations. No additional scalar tower or
abstract replacement for the section ring is introduced.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean.AffineSchemePoint

variable {X : Scheme} {U : X.Opens} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- The defining section evaluates nontrivially at every genuine basic-open point. -/
theorem sectionEvaluation_mapOfLE_basicOpen_ne_zero (s : Γ(X, U))
    (q : AffineSchemePoint f (X.basicOpen s)) :
    sectionEvaluation f (mapOfLE f (X.basicOpen_le s) q) s ≠ 0 := by
  rw [sectionEvaluation_ne_zero_iff_mem_basicOpen, mapOfLE_comp_ι]
  exact (q.1 default).property

/-- The actual basic-open inclusion, with its nonvanishing range recorded. -/
def basicOpenPointMap (s : Γ(X, U)) (q : AffineSchemePoint f (X.basicOpen s)) :
    {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0} :=
  ⟨mapOfLE f (X.basicOpen_le s) q, sectionEvaluation_mapOfLE_basicOpen_ne_zero f s q⟩

/-- The nonvanishing points factor uniquely through the actual scheme basic open. -/
theorem basicOpenPointMap_bijective (s : Γ(X, U)) :
    Function.Bijective (basicOpenPointMap f s) := by
  constructor
  · intro q q' h
    apply mapOfLE_injective f (X.basicOpen_le s)
    exact congrArg Subtype.val h
  · rintro ⟨p, hp⟩
    have hx : (p.1 ≫ U.ι) default ∈ X.basicOpen s :=
      (sectionEvaluation_ne_zero_iff_mem_basicOpen f p s).mp hp
    obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f (X.basicOpen s)
      (p.1 ≫ U.ι) (by simpa only [Category.assoc] using p.2) hx
    refine ⟨q, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply (cancel_mono U.ι).1
    change (mapOfLE f (X.basicOpen_le s) q).1 ≫ U.ι = p.1 ≫ U.ι
    rw [mapOfLE_comp_ι]
    exact hq

/-- The geometric principal-open point equivalence, including empty cases. -/
def basicOpenPointEquiv (s : Γ(X, U)) :
    AffineSchemePoint f (X.basicOpen s) ≃
      {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0} :=
  Equiv.ofBijective (basicOpenPointMap f s) (basicOpenPointMap_bijective f s)

@[simp]
theorem basicOpenPointEquiv_apply_coe (s : Γ(X, U))
    (q : AffineSchemePoint f (X.basicOpen s)) :
    (basicOpenPointEquiv f s q).val = mapOfLE f (X.basicOpen_le s) q := rfl

/-- The inverse equivalence is a genuine lift of precisely the original point. -/
@[simp]
theorem mapOfLE_basicOpenPointEquiv_symm (s : Γ(X, U))
    (p : {p : AffineSchemePoint f U // sectionEvaluation f p s ≠ 0}) :
    mapOfLE f (X.basicOpen_le s) ((basicOpenPointEquiv f s).symm p) = p.val :=
  congrArg Subtype.val ((basicOpenPointEquiv f s).apply_symm_apply p)

/-- Evaluation of a literal localization fraction at an actual basic-open point.
Once the fraction equation is supplied, affineness is unnecessary. -/
theorem sectionEvaluation_eq_div_of_fraction (s : Γ(X, U))
    (q : AffineSchemePoint f (X.basicOpen s)) (b : Γ(X, X.basicOpen s))
    (n : ℕ) (a : Γ(X, U))
    (hfrac : b * (affineSectionRestriction (X.basicOpen_le s) s) ^ n =
      affineSectionRestriction (X.basicOpen_le s) a) :
    sectionEvaluation f q b =
      sectionEvaluation f (mapOfLE f (X.basicOpen_le s) q) a /
        sectionEvaluation f (mapOfLE f (X.basicOpen_le s) q) s ^ n := by
  let ev : Γ(X, X.basicOpen s) →+* ℂ :=
    ((X.basicOpen s).topIso.inv ≫ q.1.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
  have heq : sectionEvaluation f q b *
      sectionEvaluation f q (affineSectionRestriction (X.basicOpen_le s) s) ^ n =
      sectionEvaluation f q (affineSectionRestriction (X.basicOpen_le s) a) := by
    simpa only [map_mul, map_pow] using congrArg ev hfrac
  apply (eq_div_iff (pow_ne_zero n (sectionEvaluation_mapOfLE_basicOpen_ne_zero f s q))).mpr
  simpa only [sectionEvaluation_mapOfLE] using heq

/-- Every actual section on a principal open is a literal fraction of ambient
sections for the actual restriction map. -/
theorem exists_section_fraction (hU : IsAffineOpen U) (s : Γ(X, U))
    (b : Γ(X, X.basicOpen s)) :
    ∃ (n : ℕ) (a : Γ(X, U)),
      b * (affineSectionRestriction (X.basicOpen_le s) s) ^ n =
        affineSectionRestriction (X.basicOpen_le s) a := by
  letI := hU.isLocalization_basicOpen s
  exact IsLocalization.Away.surj s b

end ArithCoh.Archimedean.AffineSchemePoint
