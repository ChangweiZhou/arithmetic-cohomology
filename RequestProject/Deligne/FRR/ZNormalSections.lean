import RequestProject.Deligne.FRR.ZChartSections
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Row Z15 (iii), reverse inclusion: normality on an integral scheme (worker wF1)

The two steps behind `{f : D + div f ≥ 0} ⊆ L(φ_D)` on FRR's regular surface:
* `frrZ_ufd_isInteger_of_local`: in a UFD `R` with fraction field `F`, an `x ∈ F` that lies in `R_(π)` for every
  prime `π` (`x·s = r` with `π ∤ s`) lies in `R` (reduced fraction `n/d`: a prime `π ∣ d` would divide `n`).
  On FRR's surface the stalks are UFDs and every height-one prime `(π)` of `O_{X,x}` comes from a codimension-one
  point `q ⤳ x` with `O_{X,q} ⊆ O_{X,x,(π)}` (FRR's `frrCanonical_heightOne_point`), so `ord_q f ≥ 0` for all such
  `q` gives `f ∈ O_{X,x}`.
* `frrZ_germ_eq_stalk`, `frrZ_exists_section_of_stalks`: on an integral scheme, `f ∈ K(X)` lying in the image of
  every stalk `O_{X,x}`, `x ∈ U`, is the germ of a section over `U` (glue the local representatives; they agree
  because germs at the generic point are injective).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom

namespace ArithCoh.Deligne.FRR

section UFD
variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- **Krull's membership criterion in a UFD.** -/
theorem frrZ_ufd_isInteger_of_local (x : F)
    (H : ∀ π : R, Prime π → ∃ r s : R, ¬ π ∣ s ∧ x * algebraMap R F s = algebraMap R F r) :
    IsLocalization.IsInteger R x := by
  rw [← IsFractionRing.isUnit_den_iff]
  by_contra hd
  set n := IsFractionRing.num R x
  set d : R := (IsFractionRing.den R x : R)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den R x).2
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd hd0
  have hpp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  obtain ⟨r, s, hs, hrs⟩ := H p hpp
  have hdF : algebraMap R F d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den R x).2
  have hx : x = algebraMap R F n / algebraMap R F d := (IsFractionRing.mk'_num_den' R x).symm
  have hns : n * s = r * d := by
    apply IsFractionRing.injective R F
    rw [map_mul, map_mul, ← hrs, hx]
    field_simp
  have hpn : p ∣ n := by
    have : p ∣ n * s := hns ▸ dvd_mul_of_dvd_right hpd r
    exact (hpp.dvd_or_dvd this).resolve_right hs
  exact hpp.not_unit (IsFractionRing.num_den_reduced R x hpn hpd)

end UFD

section Gluing
variable {X : Scheme.{0}} [IsIntegral X]

theorem frrZ_generic_mem {U : X.Opens} {x : X} (hx : x ∈ U) : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

/-- The germ at the generic point factors through every stalk of `U`. -/
theorem frrZ_germ_eq_stalk {U : X.Opens} (hU : genericPoint X ∈ U) {y : X} (hy : y ∈ U) (s : Γ(X, U)) :
    frrZGerm U hU s = algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ U y hy s) := by
  change (X.presheaf.germ U (genericPoint X) hU).hom s =
    (X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial)).hom
      ((X.presheaf.germ U y hy).hom s)
  rw [← CommRingCat.comp_apply, X.presheaf.germ_stalkSpecializes]

/-- **Sections from stalks**: `f ∈ ⋂_{x ∈ U} O_{X,x}` inside `K(X)` is the germ of a section over `U`. -/
theorem frrZ_exists_section_of_stalks {U : X.Opens} (hU : genericPoint X ∈ U) (f : X.functionField)
    (h : ∀ x ∈ U, ∃ r : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField r = f) :
    ∃ t : Γ(X, U), frrZGerm U hU t = f := by
  have h' : ∀ x : U, ∃ (W : X.Opens) (hxW : x.1 ∈ W) (s : Γ(X, W)),
      algebraMap (X.presheaf.stalk x.1) X.functionField (X.presheaf.germ W x.1 hxW s) = f := by
    intro x
    obtain ⟨r, hr⟩ := h x.1 x.2
    obtain ⟨W, hxW, s, hs⟩ := X.presheaf.germ_exist x.1 r
    exact ⟨W, hxW, s, by rw [hs, hr]⟩
  choose W hxW s hs using h'
  let W' : U → X.Opens := fun x => W x ⊓ U
  have hxW' : ∀ x : U, x.1 ∈ W' x := fun x => ⟨hxW x, x.2⟩
  have hgW' : ∀ x : U, genericPoint X ∈ W' x := fun x => frrZ_generic_mem (hxW' x)
  let sf : ∀ x : U, Γ(X, W' x) := fun x => resO inf_le_left (s x)
  have hsf : ∀ x : U, frrZGerm (W' x) (hgW' x) (sf x) = f := fun x => by
    rw [frrZGerm_res, frrZ_germ_eq_stalk _ (hxW x), hs]
  have hcomp : TopCat.Presheaf.IsCompatible X.sheaf.1 W' sf := by
    intro i j
    have hij : genericPoint X ∈ W' i ⊓ W' j := ⟨hgW' i, hgW' j⟩
    apply frrZGerm_injective _ hij
    change frrZGerm _ hij (resO inf_le_left (sf i)) = frrZGerm _ hij (resO inf_le_right (sf j))
    exact (frrZGerm_res (inf_le_left : W' i ⊓ W' j ≤ W' i) hij (sf i)).trans ((hsf i).trans ((hsf j).symm.trans
      (frrZGerm_res (inf_le_right : W' i ⊓ W' j ≤ W' j) hij (sf j)).symm))
  obtain ⟨t, ht, -⟩ := X.sheaf.existsUnique_gluing' W' U (fun x => homOfLE inf_le_right)
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW' ⟨x, hx⟩⟩) sf hcomp
  refine ⟨t, ?_⟩
  let x0 : U := ⟨genericPoint X, hU⟩
  have h0 : resO inf_le_right t = sf x0 := ht x0
  rw [← frrZGerm_res (inf_le_right : W' x0 ≤ U) (hgW' x0), h0, hsf]

end Gluing

end ArithCoh.Deligne.FRR
