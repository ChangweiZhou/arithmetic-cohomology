module

public import RequestProject.Archimedean.AffinePointRestriction
public import RequestProject.Archimedean.SmoothAffinePointPresentation

/-!
# Genuine global complex points and affine factorization

The global point carrier is a rigid wrapper around the actual over-base
scheme morphism. It is distinct from the existing affine section-evaluation
carrier, including for a nonaffine open. This module supplies only the genuine
inclusions, their ranges, and affine coverage; it installs no topology.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

/-- A rigid wrapper for a genuine global point over the specified complex base. -/
structure GlobalSchemePoint where
  point : {p : Spec (CommRingCat.of ℂ) ⟶ X //
    p ≫ f = 𝟙 (Spec (CommRingCat.of ℂ))}

namespace GlobalSchemePoint

/-- Equality is exactly equality of the actual scheme morphisms. -/
@[ext]
theorem ext {p q : GlobalSchemePoint f} (h : p.point.val = q.point.val) : p = q := by
  have hp : p.point = q.point := Subtype.ext h
  cases p
  cases q
  cases hp
  rfl

/-- The wrapper retains exactly the original over-base scheme-point subtype. -/
def equivRawPoint : GlobalSchemePoint f ≃
    {p : Spec (CommRingCat.of ℂ) ⟶ X // p ≫ f = 𝟙 (Spec (CommRingCat.of ℂ))} where
  toFun := GlobalSchemePoint.point
  invFun := GlobalSchemePoint.mk
  left_inv := by intro p; cases p; rfl
  right_inv := by intro p; rfl

end GlobalSchemePoint

namespace AffineSchemePoint

/-- Inclusion into global points is the actual composition with the open immersion. -/
def toGlobalPoint (U : X.Opens) (p : AffineSchemePoint f U) : GlobalSchemePoint f :=
  ⟨⟨p.1 ≫ U.ι, by simpa only [Category.assoc] using p.2⟩⟩

@[simp]
theorem toGlobalPoint_point (U : X.Opens) (p : AffineSchemePoint f U) :
    (toGlobalPoint f U p).point.val = p.1 ≫ U.ι := rfl

/-- Actual open inclusions identify no distinct scheme-valued points. -/
theorem toGlobalPoint_injective (U : X.Opens) :
    Function.Injective (toGlobalPoint f U) := by
  intro p q h
  apply Subtype.ext
  apply (cancel_mono U.ι).1
  exact congrArg (fun p : GlobalSchemePoint f => p.point.val) h

/-- Restricting an open point preserves its actual global point. -/
@[simp]
theorem toGlobalPoint_mapOfLE {U V : X.Opens} (e : V ≤ U)
    (q : AffineSchemePoint f V) :
    toGlobalPoint f U (mapOfLE f e q) = toGlobalPoint f V q := by
  apply GlobalSchemePoint.ext
  exact mapOfLE_comp_ι f e q

/-- The range is exactly membership of the underlying point in the given open.
No affineness hypothesis is needed for this geometric factorization. -/
theorem mem_range_toGlobalPoint_iff (U : X.Opens) (p : GlobalSchemePoint f) :
    p ∈ Set.range (toGlobalPoint f U) ↔ p.point.val default ∈ U := by
  constructor
  · rintro ⟨q, rfl⟩
    exact (q.1 default).property
  · intro hp
    obtain ⟨q, hq⟩ := exists_affineSchemePoint_of_mem f U p.point.val p.point.property hp
    refine ⟨q, ?_⟩
    apply GlobalSchemePoint.ext
    exact hq

end AffineSchemePoint

namespace GlobalSchemePoint

/-- Every genuine global complex point lies in the image of an actual affine open. -/
theorem exists_affinePoint (p : GlobalSchemePoint f) :
    ∃ (U : X.affineOpens) (q : AffineSchemePoint f U.val),
      AffineSchemePoint.toGlobalPoint f U.val q = p := by
  obtain ⟨U, hU, hpU, _⟩ := exists_isAffineOpen_mem_and_subset
    (U := (⊤ : X.Opens)) (x := p.point.val default) (by simp)
  obtain ⟨q, hq⟩ := (AffineSchemePoint.mem_range_toGlobalPoint_iff f U p).mpr hpU
  exact ⟨⟨U, hU⟩, q, hq⟩

end GlobalSchemePoint

end ArithCoh.Archimedean
