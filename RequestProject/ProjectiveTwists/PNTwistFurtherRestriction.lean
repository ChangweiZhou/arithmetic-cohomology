module

public import RequestProject.ProjectiveTwists.PNTwistIntersection

/-!
# Further basic-open restrictions and common triple-intersection frames

The restriction square below starts with an arbitrary section on a product basic
open. Thus it is stronger than coordinate-to-product compatibility. All its maps
are the actual sheaf restriction and the actual homogeneous-localization map.
The frame-independence theorem also works on any homogeneous basic open admitting
two coordinate factorizations, and therefore gives a common triple target.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization ArithCoh.Geom ArithCoh.ProjectiveTwists

namespace ArithCoh.ProjectiveTwists

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- An already localized coordinate power maps to the same coordinate power in
any further product localization. This is an identity of actual units. -/
lemma coordinatePowerAtProduct_further {f g h x y : A}
    (hx : x = f * g) (hy : y = x * h) (n : ℤ) :
    Units.map (awayLocalizationMap (show x ∣ y from ⟨h, hy⟩)).toMonoidHom
      (coordinatePowerAtProduct hx n) =
    coordinatePowerAtProduct (show y = f * (g * h) by rw [hy, hx, mul_assoc]) n := by
  apply Units.ext
  change awayLocalizationMap (show x ∣ y from ⟨h, hy⟩)
      (awayLocalizationMap (show f ∣ x from ⟨g, hx⟩)
        (coordinateUnit f ^ n : (Localization.Away f)ˣ)) =
    awayLocalizationMap (show f ∣ y from ⟨g * h, by rw [hy, hx, mul_assoc]⟩)
      (coordinateUnit f ^ n : (Localization.Away f)ˣ)
  exact congrArg (fun q : Localization.Away f →+* Localization.Away y =>
    q (coordinateUnit f ^ n : (Localization.Away f)ˣ))
    (awayLocalizationMap_comp (show f ∣ x from ⟨g, hx⟩)
      (show x ∣ y from ⟨h, hy⟩))

/-- The genuine coordinate frame on a product open commutes with every further
homogeneous localization, without requiring an element to extend to a chart. -/
lemma coordinateFrameAtProduct_restriction {f g h x y : A} {e d : ℕ}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 e) (hh : h ∈ 𝒜 d)
    (hx : x = f * g) (hy : y = x * h) (n : ℤ) (r : Away 𝒜 x) :
    localizedDegreeRestriction 𝒜 hh hy n (coordinateFrameAtProduct 𝒜 hf hg hx n r) =
      coordinateFrameAtProduct 𝒜 hf (SetLike.mul_mem_graded hg hh)
        (show y = f * (g * h) by rw [hy, hx, mul_assoc]) n
        (HomogeneousLocalization.awayMap 𝒜 hh hy r) := by
  have hu := congrArg Units.val (coordinatePowerAtProduct_further hx hy n)
  apply Subtype.ext
  change awayLocalizationMap (show x ∣ y from ⟨h, hy⟩)
      ((coordinatePowerAtProduct hx n : Localization.Away x) * r.val) =
    (coordinatePowerAtProduct (show y = f * (g * h) by rw [hy, hx, mul_assoc]) n :
      Localization.Away y) * (HomogeneousLocalization.awayMap 𝒜 hh hy r).val
  rw [map_mul, awayLocalizationMap_val 𝒜 hh hy]
  change awayLocalizationMap (show x ∣ y from ⟨h, hy⟩)
      (coordinatePowerAtProduct hx n : Localization.Away x) =
    (coordinatePowerAtProduct (show y = f * (g * h) by rw [hy, hx, mul_assoc]) n :
      Localization.Away y) at hu
  rw [hu]

end ArithCoh.ProjectiveTwists

namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)

/-- The canonical function equivalence does not depend on how the positive
homogeneous degree was witnessed: its inverse is always `awayToSection`. -/
lemma basicSectionRingEquiv_degree_independent
    (f : MvPolynomial (Fin (N + 1)) R) {d e : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d)
    (hf' : f ∈ grading R N e) (he : 0 < e) :
    basicSectionRingEquiv R N f hf hd = basicSectionRingEquiv R N f hf' he := by
  apply RingEquiv.ext
  intro s
  apply (basicSectionRingEquiv R N f hf hd).symm.injective
  rw [RingEquiv.symm_apply_apply, basicSectionRingEquiv_symm,
    ← basicSectionRingEquiv_symm R N f hf' he, RingEquiv.symm_apply_apply]

/-- Generic positive-basic-open version of the actual structure-function
restriction square. The source section need not extend to a coordinate chart. -/
lemma basicSectionRingEquiv_restrict_mul
    {f g x : MvPolynomial (Fin (N + 1)) R} {d e k : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d)
    (hg : g ∈ grading R N e) (hx : x = f * g)
    (hxf : x ∈ grading R N k) (hk : 0 < k)
    (h : Proj.basicOpen (grading R N) x ≤ Proj.basicOpen (grading R N) f)
    (s : Γ(space R N, Proj.basicOpen (grading R N) f)) :
    basicSectionRingEquiv R N x hxf hk (resO h s) =
      HomogeneousLocalization.awayMap (grading R N) hg hx
        (basicSectionRingEquiv R N f hf hd s) := by
  obtain ⟨a, rfl⟩ := (basicSectionRingEquiv R N f hf hd).symm.surjective s
  rw [RingEquiv.apply_symm_apply, basicSectionRingEquiv_symm]
  apply (basicSectionRingEquiv R N x hxf hk).symm.injective
  rw [RingEquiv.symm_apply_apply, basicSectionRingEquiv_symm]
  exact awaySection_restrict R N hg hx a h

/-- Actual coordinate functions commute with product-to-product restriction. -/
lemma twistSectionToAway_further_restrict (n : ℤ) (i : Fin (N + 1))
    {g h x y : MvPolynomial (Fin (N + 1)) R} {e d : ℕ}
    (hg : g ∈ grading R N e) (hh : h ∈ grading R N d)
    (hx : x = X i * g) (hy : y = x * h)
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) x)) :
    twistSectionToAway R N n i y
      ((show y = X i * (g * h) by rw [hy, hx, mul_assoc]) ▸
        SetLike.mul_mem_graded (coordinate_mem R N i) (SetLike.mul_mem_graded hg hh))
      (by omega)
      (productBasicOpen_le R N i (show y = X i * (g * h) by rw [hy, hx, mul_assoc]))
      ((PNTwist R N n).presheaf.map
        (homOfLE (Proj.basicOpen_mono (grading R N) x y ⟨h, hy⟩)).op s) =
    HomogeneousLocalization.awayMap (grading R N) hh hy
      (twistSectionToAway R N n i x
        (hx ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega)
        (productBasicOpen_le R N i hx) s) := by
  change basicSectionRingEquiv R N y _ _
      (twistChartSections R N n i _
        ((PNTwist R N n).presheaf.map
          (homOfLE (Proj.basicOpen_mono (grading R N) x y ⟨h, hy⟩)).op s)) =
    HomogeneousLocalization.awayMap (grading R N) hh hy
      (basicSectionRingEquiv R N x _ _ (twistChartSections R N n i _ s))
  rw [twistChartSections_res R N n i (productBasicOpen_le R N i hx)
    (Proj.basicOpen_mono (grading R N) x y ⟨h, hy⟩)]
  exact basicSectionRingEquiv_restrict_mul R N
    (hx ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg) (by omega) hh hy
    ((show y = X i * (g * h) by rw [hy, hx, mul_assoc]) ▸
      SetLike.mul_mem_graded (coordinate_mem R N i) (SetLike.mul_mem_graded hg hh))
    (by omega) (Proj.basicOpen_mono (grading R N) x y ⟨h, hy⟩)
    (twistChartSections R N n i (productBasicOpen_le R N i hx) s)

/-- Genuine product-to-product naturality for arbitrary sections on the source
intersection. The two vertical maps are actual restriction maps. -/
theorem PNTwist_productSections_restrict (n : ℤ) (i : Fin (N + 1))
    {g h x y : MvPolynomial (Fin (N + 1)) R} {e d : ℕ}
    (hg : g ∈ grading R N e) (hh : h ∈ grading R N d)
    (hx : x = X i * g) (hy : y = x * h)
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) x)) :
    PNTwist_productSections R N n i (SetLike.mul_mem_graded hg hh)
      (show y = X i * (g * h) by rw [hy, hx, mul_assoc])
      ((PNTwist R N n).presheaf.map
        (homOfLE (Proj.basicOpen_mono (grading R N) x y ⟨h, hy⟩)).op s) =
    localizedDegreeRestriction (grading R N) hh hy n
      (PNTwist_productSections R N n i hg hx s) := by
  change coordinateFrameAtProduct (grading R N) (coordinate_mem R N i)
      (SetLike.mul_mem_graded hg hh)
      (show y = X i * (g * h) by rw [hy, hx, mul_assoc]) n
      (twistSectionToAway R N n i y _ _ _
        ((PNTwist R N n).presheaf.map
          (homOfLE (Proj.basicOpen_mono (grading R N) x y ⟨h, hy⟩)).op s)) =
    localizedDegreeRestriction (grading R N) hh hy n
      (coordinateFrameAtProduct (grading R N) (coordinate_mem R N i) hg hx n
        (twistSectionToAway R N n i x _ _ _ s))
  rw [twistSectionToAway_further_restrict R N n i hg hh hx hy]
  exact (coordinateFrameAtProduct_restriction (grading R N)
    (coordinate_mem R N i) hg hh hx hy n _).symm

/-- The actual ratio unit on an arbitrary common basic open is the actual
homogeneous fraction `Xj/Xi` restricted from the i-th chart. -/
lemma basicRatioUnit_val_of_product (i j : Fin (N + 1))
    {g x : MvPolynomial (Fin (N + 1)) R} {e d : ℕ}
    (hg : g ∈ grading R N e) (hx : x = X i * g)
    (hxf : x ∈ grading R N d) (hd : 0 < d)
    (hj : Proj.basicOpen (grading R N) x ≤ standardOpen R N j) :
    (basicRatioUnit R N x hxf hd i j (productBasicOpen_le R N i hx) hj :
      Away (grading R N) x) =
    HomogeneousLocalization.awayMap (grading R N) hg hx (coordinateFraction R N i j) := by
  change basicSectionRingEquiv R N x hxf hd
    (coordinateRatioUnitOn R N i j (productBasicOpen_le R N i hx) hj :
      Γ(space R N, Proj.basicOpen (grading R N) x)) = _
  rw [coordinateRatioUnitOn_val]
  have ha : basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
      (coordinateSection R N i j) = coordinateFraction R N i j := by
    change basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos
      ((basicSectionRingEquiv R N (X i) (coordinate_mem R N i) one_pos).symm
        (coordinateFraction R N i j)) = coordinateFraction R N i j
    exact RingEquiv.apply_symm_apply _ _
  exact (basicSectionRingEquiv_restrict_mul R N (coordinate_mem R N i) one_pos
    hg hx hxf hd (productBasicOpen_le R N i hx) (coordinateSection R N i j)).trans
      (congrArg (HomogeneousLocalization.awayMap (grading R N) hg hx) ha)


/-- The genuine degree-one frame identity on every homogeneous basic open
admitting both coordinate factorizations. -/
lemma basicFrame_mul_ratio_one (i j : Fin (N + 1))
    {g h x : MvPolynomial (Fin (N + 1)) R} {e d : ℕ}
    (hg : g ∈ grading R N e) (hxi : x = X i * g) (hxj : x = X j * h)
    (hxf : x ∈ grading R N d) (hd : 0 < d) :
    coordinatePowerAtProduct hxi 1 *
      Units.map (algebraMap (Away (grading R N) x) (Localization.Away x)).toMonoidHom
        (basicRatioUnit R N x hxf hd i j
          (productBasicOpen_le R N i hxi) (productBasicOpen_le R N j hxj)) =
      coordinatePowerAtProduct hxj 1 := by
  apply Units.ext
  rw [Units.val_mul, coordinatePowerAtProduct_one_val, coordinatePowerAtProduct_one_val,
    Units.coe_map]
  change algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away x) (X i) *
      (basicRatioUnit R N x hxf hd i j
        (productBasicOpen_le R N i hxi) (productBasicOpen_le R N j hxj) :
          Away (grading R N) x).val =
    algebraMap (MvPolynomial (Fin (N + 1)) R) (Localization.Away x) (X j)
  rw [basicRatioUnit_val_of_product R N i j hg hxi hxf hd]
  have hu := congrArg (awayLocalizationMap (show X (R := R) i ∣ x from ⟨g, hxi⟩))
    (coordinateUnit_mul_fraction R N i j)
  rw [map_mul, awayLocalizationMap_val (grading R N) hg hxi] at hu
  simpa only [coordinateUnit, awayLocalizationMap_algebraMap] using hu

/-- All integer frame powers obey the same actual identity, including inverse
powers; no domain or nonvanishing assumption is needed. -/
lemma basicFrame_mul_ratio (n : ℤ) (i j : Fin (N + 1))
    {g h x : MvPolynomial (Fin (N + 1)) R} {e d : ℕ}
    (hg : g ∈ grading R N e) (hxi : x = X i * g) (hxj : x = X j * h)
    (hxf : x ∈ grading R N d) (hd : 0 < d) :
    coordinatePowerAtProduct hxi n *
      Units.map (algebraMap (Away (grading R N) x) (Localization.Away x)).toMonoidHom
        (basicRatioUnit R N x hxf hd i j
          (productBasicOpen_le R N i hxi) (productBasicOpen_le R N j hxj) ^ n) =
      coordinatePowerAtProduct hxj n := by
  rw [map_zpow, coordinatePowerAtProduct_eq_zpow_one R N hxi n,
    coordinatePowerAtProduct_eq_zpow_one R N hxj n, ← mul_zpow,
    basicFrame_mul_ratio_one R N i j hg hxi hxj hxf hd]

lemma basicSectionRingEquiv_ratio_power
    (x : MvPolynomial (Fin (N + 1)) R) {d : ℕ}
    (hxf : x ∈ grading R N d) (hd : 0 < d) (n : ℤ) (i j : Fin (N + 1))
    (hi : Proj.basicOpen (grading R N) x ≤ standardOpen R N i)
    (hj : Proj.basicOpen (grading R N) x ≤ standardOpen R N j) :
    basicSectionRingEquiv R N x hxf hd
      (resO (le_inf hi hj) (↑(coordinateRatioUnit R N i j ^ n))) =
      (↑(basicRatioUnit R N x hxf hd i j hi hj ^ n) : Away (grading R N) x) := by
  rw [resO_unit_zpow]
  exact congrArg Units.val (map_zpow
    (Units.map (basicSectionRingEquiv R N x hxf hd).toRingHom.toMonoidHom)
    (coordinateRatioUnitOn R N i j hi hj) n)

/-- Any two available coordinate frames produce literally the same element of
the same actual degree-n localization, even beyond pairwise intersections. -/
theorem PNTwist_productSections_independent (n : ℤ) (i j : Fin (N + 1))
    {g h x : MvPolynomial (Fin (N + 1)) R} {e d : ℕ}
    (hg : g ∈ grading R N e) (hh : h ∈ grading R N d)
    (hxi : x = X i * g) (hxj : x = X j * h)
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) x)) :
    PNTwist_productSections R N n i hg hxi s =
      PNTwist_productSections R N n j hh hxj s := by
  let hxf := hxi ▸ SetLike.mul_mem_graded (coordinate_mem R N i) hg
  have hd : 0 < 1 + e := by omega
  have hc := congrArg (basicSectionRingEquiv R N x hxf hd)
    (PNTwist_transition R N n i j
      (le_inf (productBasicOpen_le R N i hxi) (productBasicOpen_le R N j hxj)) s)
  rw [map_mul, basicSectionRingEquiv_ratio_power R N x hxf hd n i j
    (productBasicOpen_le R N i hxi) (productBasicOpen_le R N j hxj)] at hc
  have hu := congrArg Units.val (basicFrame_mul_ratio R N n i j hg hxi hxj hxf hd)
  apply Subtype.ext
  change (coordinatePowerAtProduct hxi n : Localization.Away x) *
      (basicSectionRingEquiv R N x hxf hd (twistChartSections R N n i _ s)).val =
    (coordinatePowerAtProduct hxj n : Localization.Away x) *
      (basicSectionRingEquiv R N x hxf hd (twistChartSections R N n j _ s)).val
  rw [hc, HomogeneousLocalization.val_mul, ← mul_assoc]
  change (coordinatePowerAtProduct hxi n : Localization.Away x) *
      (↑(basicRatioUnit R N x hxf hd i j
        (productBasicOpen_le R N i hxi) (productBasicOpen_le R N j hxj) ^ n) :
          Away (grading R N) x).val =
    (coordinatePowerAtProduct hxj n : Localization.Away x) at hu
  rw [hu]

/-- One common section identification on the literal triple-product basic open. -/
abbrev PNTwist_tripleSections (n : ℤ) (i j k : Fin (N + 1)) :=
  PNTwist_productSections R N n i
    (SetLike.mul_mem_graded (coordinate_mem R N j) (coordinate_mem R N k))
    (mul_assoc (X i) (X j) (X k))

/-- An arbitrary section on a pairwise intersection restricts compatibly to the
canonical triple-intersection identification. -/
theorem PNTwist_tripleSections_res_pair (n : ℤ) (i j k : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) (X i * X j))) :
    PNTwist_tripleSections R N n i j k
      ((PNTwist R N n).presheaf.map
        (homOfLE (Proj.basicOpen_mono (grading R N) (X i * X j)
          ((X i * X j) * X k) ⟨X k, rfl⟩)).op s) =
    localizedDegreeRestriction (grading R N) (coordinate_mem R N k) rfl n
      (PNTwist_pairSections R N n i j s) :=
  PNTwist_productSections_restrict R N n i
    (coordinate_mem R N j) (coordinate_mem R N k) rfl rfl s

/-- The middle coordinate gives the same element in the same triple localization. -/
theorem PNTwist_tripleSections_middle (n : ℤ) (i j k : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) ((X i * X j) * X k))) :
    PNTwist_tripleSections R N n i j k s =
      PNTwist_productSections R N n j
        (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N k))
        (show (X i * X j) * X k = X j * (X i * X k) by ac_rfl) s :=
  PNTwist_productSections_independent R N n i j
    (SetLike.mul_mem_graded (coordinate_mem R N j) (coordinate_mem R N k))
    (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N k))
    (mul_assoc (X i) (X j) (X k)) (by ac_rfl) s

/-- The last coordinate gives the same element in the same triple localization. -/
theorem PNTwist_tripleSections_right (n : ℤ) (i j k : Fin (N + 1))
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) ((X i * X j) * X k))) :
    PNTwist_tripleSections R N n i j k s =
      PNTwist_productSections R N n k
        (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N j))
        (mul_comm (X i * X j) (X k)) s :=
  PNTwist_productSections_independent R N n i k
    (SetLike.mul_mem_graded (coordinate_mem R N j) (coordinate_mem R N k))
    (SetLike.mul_mem_graded (coordinate_mem R N i) (coordinate_mem R N j))
    (mul_assoc (X i) (X j) (X k)) (mul_comm (X i * X j) (X k)) s

end ArithCoh.Projective
