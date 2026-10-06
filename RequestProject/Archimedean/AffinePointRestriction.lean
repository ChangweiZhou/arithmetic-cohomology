module

public import RequestProject.Archimedean.AffineSchemePoint

/-!
# Actual open restriction on complex scheme points

Open inclusions act by genuine scheme-morphism composition. Their section
restriction preserves the scalar maps induced by the same morphism to
`Spec ℂ`, and evaluation commutes with this restriction. Nonvanishing of
an evaluated section is equivalent to membership of the genuine point in
the corresponding scheme basic open.

These statements use the established section-evaluation topology. No
global point topology, analytic openness, or manifold is asserted here.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} {U V W : X.Opens}

/-- The actual structure-sheaf restriction along an inclusion of opens. -/
def affineSectionRestriction (e : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE e).op

/-- Restriction preserves the scalar maps induced by the same geometric map. -/
theorem affineSectionScalarMap_restrict
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (e : V ≤ U) :
    affineSectionScalarMap f U ≫ affineSectionRestriction e =
      affineSectionScalarMap f V := by
  simp only [affineSectionScalarMap, affineSectionRestriction, Category.assoc,
    Scheme.Hom.appLE_map]

/-- The global sections of the actual inclusion give the same restriction. -/
theorem affineSectionRestriction_topIso_inv (e : V ≤ U) :
    U.topIso.inv ≫ (X.homOfLE e).appTop =
      affineSectionRestriction e ≫ V.topIso.inv := by
  simp only [affineSectionRestriction, Scheme.Opens.topIso_inv,
    Scheme.homOfLE_appTop, ← Functor.map_comp]
  congr 1

namespace AffineSchemePoint

variable (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- Actual scheme-morphism composition along an open inclusion. -/
def mapOfLE (e : V ≤ U) (q : AffineSchemePoint f V) : AffineSchemePoint f U :=
  ⟨q.1 ≫ X.homOfLE e, by simpa only [Category.assoc, Scheme.homOfLE_ι_assoc] using q.2⟩

/-- The inclusion retains precisely the same global scheme-valued point. -/
@[simp]
theorem mapOfLE_comp_ι (e : V ≤ U) (q : AffineSchemePoint f V) :
    (mapOfLE f e q).1 ≫ U.ι = q.1 ≫ V.ι := by
  simp only [mapOfLE, Category.assoc, Scheme.homOfLE_ι]

/-- Open inclusions do not identify distinct actual scheme-valued points. -/
theorem mapOfLE_injective (e : V ≤ U) : Function.Injective (mapOfLE f e) := by
  intro q q' h
  apply Subtype.ext
  apply (cancel_mono (X.homOfLE e)).1
  exact congrArg Subtype.val h

/-- Evaluation of a section agrees with evaluation of its actual restriction. -/
@[simp]
theorem sectionEvaluation_mapOfLE (e : V ≤ U) (q : AffineSchemePoint f V)
    (a : Γ(X, U)) :
    sectionEvaluation f (mapOfLE f e q) a =
      sectionEvaluation f q (affineSectionRestriction e a) := by
  change (U.topIso.inv ≫ (q.1 ≫ X.homOfLE e).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom a = _
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc]
  rw [affineSectionRestriction_topIso_inv]
  rfl

/-- Actual open inclusions are continuous for the section-evaluation topologies. -/
theorem continuous_mapOfLE (e : V ≤ U) : Continuous (mapOfLE f e) := by
  apply (continuous_iff f _).mpr
  intro a
  simpa only [sectionEvaluation_mapOfLE] using
    continuous_sectionEvaluation f (affineSectionRestriction e a)

/-- A complex evaluation is nonzero exactly at the genuine basic-open points.
Affineness is unnecessary for this sheaf-theoretic statement. -/
theorem sectionEvaluation_ne_zero_iff_mem_basicOpen
    (p : AffineSchemePoint f U) (s : Γ(X, U)) :
    sectionEvaluation f p s ≠ 0 ↔ (p.1 ≫ U.ι) default ∈ X.basicOpen s := by
  calc
    sectionEvaluation f p s ≠ 0 ↔
        default ∈ (Spec (CommRingCat.of ℂ)).basicOpen (p.1.appTop (U.topIso.inv s)) := by
      rw [basicOpen_eq_of_affine', PrimeSpectrum.mem_basicOpen, Scheme.default_asIdeal,
        Ideal.mem_bot]
      rfl
    _ ↔ p.1 default ∈ U.toScheme.basicOpen (U.topIso.inv s) := by
      rw [← Scheme.preimage_basicOpen_top]
      rfl
    _ ↔ (p.1 ≫ U.ι) default ∈ X.basicOpen s := by
      rw [← U.ι_image_basicOpen_topIso_inv s, Scheme.Hom.comp_apply,
        Scheme.Hom.apply_mem_image_iff]

end AffineSchemePoint

end ArithCoh.Archimedean
