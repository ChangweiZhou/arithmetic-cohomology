import FaltingsCanonicalCartierLocal
import FaltingsCanonicalCartierKrull
import FaltingsCanonicalCartierCocycle

/-! # Roadmap M2 (Lane K): orders at codimension-one points and line-frame rational functions

* `frrCanonicalOrdAt C hregular y hy : K(X)ˣ → ℤ`: the order at a codimension-one point `y`
  (the normalized valuation of the DVR `O_{X,y}`), with `_mul`, `_zpow`, `_prod`, `_eq_zero_iff`,
  `_germ_unit` (a unit section has order `0`) and `_irreducible`.
* `frrCanonical_spread_unit`: a unit of a stalk is the germ of a unit section near the point.
* `frrCanonicalLineRat U A x`: for frames `A` of a line bundle on `U` (all containing the generic
  point) the rational function `germ(g_{x,η})`; `frrCanonicalLineRat_rel`:
  `germ(g_{xy}) · f_y = f_x`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField IsLocalRing
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.CanonicalCartier
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))

/-- The order at a codimension-one point. -/
def frrCanonicalOrdAt (y : C.X) (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (g : C.X.functionFieldˣ) : ℤ :=
  haveI := frrCanonical_stalk_dvr C hregular y hy
  Multiplicative.toAdd (frrCanonicalOrd (C.X.presheaf.stalk y) C.X.functionField g)

variable {C hregular}

theorem frrCanonicalOrdAt_mul {y : C.X} (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (a b : C.X.functionFieldˣ) :
    frrCanonicalOrdAt C hregular y hy (a * b) =
      frrCanonicalOrdAt C hregular y hy a + frrCanonicalOrdAt C hregular y hy b := by
  simp only [frrCanonicalOrdAt, map_mul, toAdd_mul]

theorem frrCanonicalOrdAt_inv {y : C.X} (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (a : C.X.functionFieldˣ) :
    frrCanonicalOrdAt C hregular y hy a⁻¹ = - frrCanonicalOrdAt C hregular y hy a := by
  simp only [frrCanonicalOrdAt, map_inv, toAdd_inv]

theorem frrCanonicalOrdAt_zpow {y : C.X} (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (a : C.X.functionFieldˣ) (n : ℤ) :
    frrCanonicalOrdAt C hregular y hy (a ^ n) = n * frrCanonicalOrdAt C hregular y hy a := by
  simp only [frrCanonicalOrdAt, map_zpow, toAdd_zpow, smul_eq_mul]

theorem frrCanonicalOrdAt_prod {ι : Type*} {y : C.X}
    (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (s : Finset ι) (a : ι → C.X.functionFieldˣ) :
    frrCanonicalOrdAt C hregular y hy (∏ i ∈ s, a i) =
      ∑ i ∈ s, frrCanonicalOrdAt C hregular y hy (a i) := by
  simp only [frrCanonicalOrdAt, map_prod, toAdd_prod]

theorem frrCanonicalOrdAt_eq_zero_iff {y : C.X} (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (a : C.X.functionFieldˣ) :
    frrCanonicalOrdAt C hregular y hy a = 0 ↔
      ∃ u : (C.X.presheaf.stalk y)ˣ,
        (a : C.X.functionField) =
          algebraMap (C.X.presheaf.stalk y) C.X.functionField (u : C.X.presheaf.stalk y) := by
  haveI := frrCanonical_stalk_dvr C hregular y hy
  exact frrCanonicalOrd_eq_zero_iff a

theorem frrCanonicalOrdAt_irreducible {y : C.X} (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (a : C.X.functionFieldˣ) (ϖ : C.X.presheaf.stalk y)
    (hϖ : maximalIdeal (C.X.presheaf.stalk y) = Ideal.span {ϖ})
    (ha : (a : C.X.functionField) = algebraMap (C.X.presheaf.stalk y) C.X.functionField ϖ) :
    frrCanonicalOrdAt C hregular y hy a = 1 := by
  haveI := frrCanonical_stalk_dvr C hregular y hy
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [ha, map_zero])
  exact frrCanonicalOrd_irreducible
    (IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal ϖ hϖ0 hϖ) a ha

/-- A unit section has order zero at every codimension-one point of its domain. -/
theorem frrCanonicalOrdAt_germ_unit {y : C.X} (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    {W : C.X.Opens} (hW : genericPoint C.X ∈ W) (hyW : y ∈ W) (s : Γ(C.X, W)) (hs : IsUnit s)
    (a : C.X.functionFieldˣ) (ha : (a : C.X.functionField) = frrCanonicalGermK C.X W hW s) :
    frrCanonicalOrdAt C hregular y hy a = 0 := by
  rw [frrCanonicalOrdAt_eq_zero_iff]
  refine ⟨(hs.map (C.X.presheaf.germ W y hyW).hom).unit, ?_⟩
  rw [IsUnit.unit_spec, ha, frrCanonicalGermK_eq_stalk hW hyW]

/-- A unit of a stalk is the germ of a unit section on a neighbourhood inside `W`. -/
theorem frrCanonical_spread_unit {X : Scheme.{0}} {x : X} {W : X.Opens} (hxW : x ∈ W)
    (c : (X.presheaf.stalk x)ˣ) :
    ∃ (V : X.Opens) (hV : V ≤ W) (hxV : x ∈ V) (u : (Γ(X, V))ˣ),
      X.presheaf.germ V x hxV (u : Γ(X, V)) = c := by
  obtain ⟨V1, h1, s1, hs1⟩ := X.presheaf.germ_exist x (c : X.presheaf.stalk x)
  obtain ⟨V2, h2, s2, hs2⟩ := X.presheaf.germ_exist x ((c⁻¹ : (X.presheaf.stalk x)ˣ) :
    X.presheaf.stalk x)
  let V12 := V1 ⊓ V2
  have hx12 : x ∈ V12 := ⟨h1, h2⟩
  let p := resO (inf_le_left : V12 ≤ V1) s1 * resO (inf_le_right : V12 ≤ V2) s2
  have hp : X.presheaf.germ V12 x hx12 p = X.presheaf.germ V12 x hx12 1 := by
    simp only [p, map_mul, map_one, resO]
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hs1, hs2, Units.mul_inv]
  obtain ⟨V3, h3, i1, i2, he⟩ := X.presheaf.germ_eq x hx12 hx12 p 1 hp
  have hle : V3 ≤ V12 := i1.le
  let V := V3 ⊓ W
  have hV12 : V ≤ V12 := inf_le_left.trans hle
  have he' : resO hle p = 1 := by
    have hi : i1 = homOfLE hle := Subsingleton.elim _ _
    subst hi
    have h2 := he
    rw [map_one] at h2
    exact h2
  have hprod := congrArg (resO (inf_le_left : V ≤ V3)) he'
  simp only [p, map_mul, map_one] at hprod
  repeat erw [resO_resO] at hprod
  refine ⟨V, inf_le_right, ⟨h3, hxW⟩, ⟨resO (hV12.trans inf_le_left) s1,
    resO (hV12.trans inf_le_right) s2, hprod, by rw [mul_comm]; exact hprod⟩, ?_⟩
  · change X.presheaf.germ V x _ (resO _ s1) = _
    rw [resO, X.presheaf.germ_res_apply, hs1]

section LineRat
variable {X : Scheme.{0}} [IsIntegral X] {F : X.Modules} {U : X → X.Opens}
  (hU : ∀ x, genericPoint X ∈ U x) (A : ∀ x, ModuleTrivialOn F (U x))

omit [IsIntegral X] in
theorem frrCanonical_transition_isUnit (g : ChartCocycle U) (x y : X) :
    IsUnit (g.transition x y) :=
  ⟨⟨_, _, cocycle_mul_inv_transition g x y,
    by rw [mul_comm]; exact cocycle_mul_inv_transition g x y⟩, rfl⟩

/-- The rational function `germ(g_{x,η})` of a frame cocycle. -/
def frrCanonicalLineRat (x : X) : X.functionFieldˣ :=
  ((frrCanonical_transition_isUnit (lineFrameCocycle U A) x (genericPoint X)).map
    (frrCanonicalGermK X (U x ⊓ U (genericPoint X)) ⟨hU x, hU _⟩)).unit

theorem frrCanonicalLineRat_val (x : X) :
    (frrCanonicalLineRat hU A x : X.functionField) =
      frrCanonicalGermK X (U x ⊓ U (genericPoint X)) ⟨hU x, hU _⟩
        ((lineFrameCocycle U A).transition x (genericPoint X)) := rfl

theorem frrCanonicalLineRat_rel (x y : X) :
    frrCanonicalGermK X (U x ⊓ U y) ⟨hU x, hU y⟩ ((lineFrameCocycle U A).transition x y) *
      (frrCanonicalLineRat hU A y : X.functionField) = frrCanonicalLineRat hU A x := by
  let η := genericPoint X
  let W := U x ⊓ U y ⊓ U η
  have hW : η ∈ W := ⟨⟨hU x, hU y⟩, hU η⟩
  have hc := (lineFrameCocycle U A).composition x y η W
    (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right
  have h := congrArg (frrCanonicalGermK X W hW) hc
  rw [map_mul, frrCanonicalGermK_res, frrCanonicalGermK_res, frrCanonicalGermK_res] at h
  rw [frrCanonicalLineRat_val, frrCanonicalLineRat_val]
  exact h

end LineRat

end ArithCoh.Faltings.CanonicalCartier
