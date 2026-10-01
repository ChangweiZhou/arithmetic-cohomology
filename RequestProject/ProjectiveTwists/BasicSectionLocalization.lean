module

public import RequestProject.ProjectiveTwists.CoordinateRatios
public import RequestProject.ProjectiveTwists.LocalizationRestriction

/-!
# Basic-open sections and actual homogeneous localization

The canonical structure-function equivalence and its restriction law are independent
of the construction of the projective twisting sheaf.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.ProjectiveTwists
namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The canonical degree-zero homogeneous localization equals actual basic-open functions. -/
def basicSectionRingEquiv (f : MvPolynomial (Fin (N + 1)) R) {d : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d) :
    Γ(space R N, Proj.basicOpen (grading R N) f) ≃+* Away (grading R N) f :=
  (Proj.basicOpenIsoAway (grading R N) f hf hd).symm.commRingCatIsoToRingEquiv

lemma basicSectionRingEquiv_symm (f : MvPolynomial (Fin (N + 1)) R) {d : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d) (a : Away (grading R N) f) :
    (basicSectionRingEquiv R N f hf hd).symm a =
      (Proj.awayToSection (grading R N) f).hom a := rfl

/-- Any positive homogeneous product containing `X_i` is a subopen of its chart. -/
lemma productBasicOpen_le (i : Fin (N + 1))
    {g x : MvPolynomial (Fin (N + 1)) R} (hx : x = X i * g) :
    Proj.basicOpen (grading R N) x ≤ standardOpen R N i :=
  Proj.basicOpen_mono (grading R N) (X i) x ⟨g, hx⟩

/-- Mathlib's actual function restriction equals its actual homogeneous localization map. -/
lemma awaySection_restrict {f g x : MvPolynomial (Fin (N + 1)) R} {e : ℕ}
    (hg : g ∈ grading R N e) (hx : x = f * g) (a : Away (grading R N) f)
    (h : Proj.basicOpen (grading R N) x ≤ Proj.basicOpen (grading R N) f) :
    resO h ((Proj.awayToSection (grading R N) f).hom a) =
      (Proj.awayToSection (grading R N) x).hom
        (HomogeneousLocalization.awayMap (grading R N) hg hx a) := by
  have hh := congrArg (fun φ => φ.hom a) (Proj.awayMap_awayToSection (grading R N) hg hx)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom] at hh
  rw [hh]
  rfl

lemma basicSectionRingEquiv_restrict (i : Fin (N + 1))
    {g x : MvPolynomial (Fin (N + 1)) R} {e : ℕ}
    (hg : g ∈ grading R N e) (hx : x = X i * g)
    (s : Γ(space R N, standardOpen R N i)) :
    basicSectionRingEquiv R N x
      (hx ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega)
        (resO (productBasicOpen_le R N i hx) s) =
      HomogeneousLocalization.awayMap (grading R N) hg hx
        (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos s) := by
  obtain ⟨a, rfl⟩ :=
    (basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm.surjective s
  rw [RingEquiv.apply_symm_apply, basicSectionRingEquiv_symm]
  apply (basicSectionRingEquiv R N x
    (hx ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega)).symm.injective
  rw [RingEquiv.symm_apply_apply, basicSectionRingEquiv_symm]
  exact awaySection_restrict R N hg hx a (productBasicOpen_le R N i hx)


end ArithCoh.Projective
