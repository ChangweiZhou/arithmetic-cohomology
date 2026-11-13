module

public import RequestProject.ProjectiveTwists.PNTwist
public import RequestProject.ProjectiveTwists.BasicSectionLocalization
public import RequestProject.ProjectiveTwists.IntersectionFrame

/-! Canonical module actions, genuine coordinate-open sections,
and coordinate-to-product restriction compatibility. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.ProjectiveTwists
namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The scalar action is induced by Mathlib's ACTUAL map from homogeneous localization
into the structure sheaf, rather than transported through an asserted section formula. -/
instance basicOpenTwistModule (n : ℤ) (f : MvPolynomial (Fin (N + 1)) R) :
    Module (Away (grading R N) f)
      Γ(PNTwist R N n, Proj.basicOpen (grading R N) f) :=
  Module.compHom _ (Proj.awayToSection (grading R N) f).hom

/-- The same canonical action, exposed for the named coordinate-open definition. -/
instance coordinateOpenTwistModule (n : ℤ) (i : Fin (N + 1)) :
    Module (Away (grading R N) (X i)) Γ(PNTwist R N n, standardOpen R N i) :=
  basicOpenTwistModule R N n (X i)

/-- On a positive-degree basic open contained in a coordinate chart, the actual chart
coordinate identifies sections linearly with the actual degree-zero localization. -/
def twistSectionToAway (n : ℤ) (i : Fin (N + 1))
    (f : MvPolynomial (Fin (N + 1)) R) {d : ℕ} (hf : f ∈ grading R N d) (hd : 0 < d)
    (hi : Proj.basicOpen (grading R N) f ≤ standardOpen R N i) :
    Γ(PNTwist R N n, Proj.basicOpen (grading R N) f) ≃ₗ[Away (grading R N) f]
      Away (grading R N) f where
  toFun s := basicSectionRingEquiv R N f hf hd (twistChartSections R N n i hi s)
  invFun a := (twistChartSections R N n i hi).symm
    ((basicSectionRingEquiv R N f hf hd).symm a)
  map_add' s t := by rw [map_add, map_add]
  map_smul' r s := by
    change basicSectionRingEquiv R N f hf hd
      (twistChartSections R N n i hi ((Proj.awayToSection (grading R N) f).hom r • s)) =
        r * basicSectionRingEquiv R N f hf hd (twistChartSections R N n i hi s)
    rw [map_smul, smul_eq_mul, map_mul,
      ← basicSectionRingEquiv_symm R N f hf hd, RingEquiv.apply_symm_apply]
  left_inv s := by simp only [RingEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  right_inv a := by simp only [LinearEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

/-- The principal chart section formula, PROVED as a module-linear equivalence:
actual sections of `O(n)` equal the actual degree-n localization module. -/
def PNTwist_sections (n : ℤ) (i : Fin (N + 1)) :
    Γ(PNTwist R N n, standardOpen R N i) ≃ₗ[Away (grading R N) (X i)]
      localizedDegree (grading R N) (Submonoid.powers (X i)) n :=
  (twistSectionToAway R N n i (X i) (coordinate_mem R N i) one_pos le_rfl).trans
    (coordinateFrame (grading R N) (X i) (coordinate_mem R N i) n)

/-- The same actual Xi^n frame after further homogeneous localization. This includes
all nonempty coordinate intersections by choosing any coordinate appearing in the product. -/
def PNTwist_productSections (n : ℤ) (i : Fin (N + 1))
    {g x : MvPolynomial (Fin (N + 1)) R} {e : ℕ}
    (hg : g ∈ grading R N e) (hx : x = X i * g) :
    Γ(PNTwist R N n, Proj.basicOpen (grading R N) x) ≃ₗ[Away (grading R N) x]
      localizedDegree (grading R N) (Submonoid.powers x) n :=
  (twistSectionToAway R N n i x
    (hx ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega)
    (productBasicOpen_le R N i hx)).trans
      (coordinateFrameAtProduct (grading R N) (coordinate_mem R N i) hg hx n)

/-- The intermediate degree-zero coordinate maps commute with the genuine restrictions. -/
lemma twistSectionToAway_restrict (n : ℤ) (i : Fin (N + 1))
    {g x : MvPolynomial (Fin (N + 1)) R} {e : ℕ}
    (hg : g ∈ grading R N e) (hx : x = X i * g)
    (s : Γ(PNTwist R N n, standardOpen R N i)) :
    twistSectionToAway R N n i x
      (hx ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega)
      (productBasicOpen_le R N i hx)
      ((PNTwist R N n).presheaf.map (homOfLE (productBasicOpen_le R N i hx)).op s) =
    HomogeneousLocalization.awayMap (grading R N) hg hx
      (twistSectionToAway R N n i (X i) (coordinate_mem R N i) one_pos le_rfl s) := by
  change basicSectionRingEquiv R N x _ _
    (twistChartSections R N n i _
      ((PNTwist R N n).presheaf.map (homOfLE (productBasicOpen_le R N i hx)).op s)) =
    HomogeneousLocalization.awayMap (grading R N) hg hx
      (basicSectionRingEquiv R N (X i) _ _ (twistChartSections R N n i le_rfl s))
  rw [twistChartSections_res R N n i le_rfl (productBasicOpen_le R N i hx),
    basicSectionRingEquiv_restrict R N i hg hx]

/-- The requested actual section/localization square commutes. The horizontal maps are
proved module-linear equivalences; the vertical maps are the actual geometric restriction
and actual semilinear homogeneous-localization restriction. -/
theorem PNTwist_sections_restrict (n : ℤ) (i : Fin (N + 1))
    {g x : MvPolynomial (Fin (N + 1)) R} {e : ℕ}
    (hg : g ∈ grading R N e) (hx : x = X i * g)
    (s : Γ(PNTwist R N n, standardOpen R N i)) :
    PNTwist_productSections R N n i hg hx
      ((PNTwist R N n).presheaf.map (homOfLE (productBasicOpen_le R N i hx)).op s) =
    localizedDegreeRestriction (grading R N) hg hx n (PNTwist_sections R N n i s) := by
  change coordinateFrameAtProduct (grading R N) (coordinate_mem R N i) hg hx n
    (twistSectionToAway R N n i x _ _ _
      ((PNTwist R N n).presheaf.map (homOfLE (productBasicOpen_le R N i hx)).op s)) =
    localizedDegreeRestriction (grading R N) hg hx n
      (coordinateFrame (grading R N) (X i) (coordinate_mem R N i) n
        (twistSectionToAway R N n i (X i) (coordinate_mem R N i) one_pos le_rfl s))
  rw [twistSectionToAway_restrict R N n i hg hx]
  exact (coordinateFrame_restriction (grading R N) (coordinate_mem R N i) hg hx n _).symm

end ArithCoh.Projective
