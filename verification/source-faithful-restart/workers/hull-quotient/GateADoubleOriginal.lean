import GateAGraphCharacter
import GateADoubleCover
import ActualTateCurveMaps

/-!
# The doubled source subgroup `H = Π_Ÿ` on the ORIGINAL `Π_X` (Gate A, premise `H`)

`GateADoubleCover` builds the doubled cover `Ÿ = Y ×_X X'` (EtTh §1) from Tate data plus a
two-chart presentation of the `2`-isogeny covering `X'`, with no unit hypothesis on `x − e`.
This module supplies that presentation on the ORIGINAL coordinate ring `R` of the original
Galois presentation `Genuine.orbifold E ℓ M false`:

* generic: for ANY `K`-algebra `S` and a solution `(x, y) ∈ S²` of a Weierstrass equation `W`,
  and a `2`-torsion point `(e, d)` of `W`, the charts `x − e`, the cofactor `g` and
  `y' = y − d + (a₁/2)(x − e)` satisfy `y'² = (x − e) g` and are coprime (`chart_rel`,
  `chart_coprime`; the same identities as `ActualTwoTorsionCover`, now in `S`);
* `uqData`: the data `UQDoubleData` on the original ring whose Tate part is LITERALLY the data
  `origData` of the graph character (so `Π_Ÿ ⊆ Π_Y` is `piYddot_le_ker_character`);
* `presPiYddot`, `presPiYddot_le`: the doubled subgroup on any presentation equal to the original
  one, contained in the kernel of the deck character;
* original instance: the `2`-torsion point is the image of `√q = z^ℓ` on the Tate curve of the
  ORIGINAL Tate structure, transported to `C • E` by the original model change;
  `doubledSubgroup`, `doubledSubgroup_le` (`Π_Ÿ ⊆ Π_Y = ker C`), and `H := doubledH`, a subgroup
  of `PiY h27 D w (graphCharacter …)`, with `[Π_Y : Π_Ÿ] ≤ 2` (`doubledH_relIndex_le_two`).
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v

namespace Iut.SourceFaithful.GateADoubleOriginal

open Iut.Anabelian Iut.Anabelian.Genuine AffOrbicurve GateAGraphCharacter

/-! ### Generic chart identities -/

section Charts
variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K) (e d : K)
  {S : Type v} [CommRing S] [Algebra K S] (x y : S)

/-- First chart `x − e`. -/
def sX : S := x - algebraMap K S e

/-- `y' = y − d + (a₁/2)(x − e)`. -/
def sY : S := y - algebraMap K S d + algebraMap K S (W.a₁ / 2) * sX e x

/-- Second chart: the cofactor of `x − e` in the cubic. -/
def cof : S := sX e x ^ 2 + algebraMap K S (ActualTwoTorsionCover.A W e) * sX e x +
  algebraMap K S (ActualTwoTorsionCover.B W e d)

theorem chart_rel (h2 : (2 : K) ≠ 0) (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0)
    (hxy : y ^ 2 + algebraMap K S W.a₁ * x * y + algebraMap K S W.a₃ * y =
      x ^ 3 + algebraMap K S W.a₂ * x ^ 2 + algebraMap K S W.a₄ * x + algebraMap K S W.a₆) :
    sY W e d x y ^ 2 = sX e x * cof W e d x := by
  have hp := congrArg (algebraMap K S) ((WeierstrassCurve.Affine.equation_iff e d).mp hP)
  have ht := congrArg (algebraMap K S) hT
  have hk : (2 : K) * (W.a₁ / 2) = W.a₁ := by field_simp
  have hk' := congrArg (algebraMap K S) hk
  simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at hp ht hk'
  simp only [sY, sX, cof, ActualTwoTorsionCover.A, ActualTwoTorsionCover.B, map_add, map_sub,
    map_mul, map_pow, map_ofNat]
  linear_combination hxy - hp - (y - algebraMap K S d) * ht +
    (x - algebraMap K S e) * (y - algebraMap K S d) * hk'

theorem chart_coprime [W.IsElliptic] (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) : IsCoprime (sX (S := S) e x) (cof W e d x) := by
  let b := algebraMap K S (ActualTwoTorsionCover.B W e d)⁻¹
  have hb : b * algebraMap K S (ActualTwoTorsionCover.B W e d) = 1 := by
    dsimp only [b]
    rw [← map_mul, inv_mul_cancel₀ (ActualTwoTorsionCover.B_ne_zero W e d hP hT), map_one]
  refine ⟨-b * (sX e x + algebraMap K S (ActualTwoTorsionCover.A W e)), b, ?_⟩
  dsimp only [cof]
  linear_combination hb

end Charts

/-! ### The data on the original Galois presentation -/

section Generic
open TemperedFundamentalGroups Pi1.Orbifold
attribute [local instance low] Classical.propDecidable
variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]
  (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point)
  (T : TateForm (canonicalValuationSubring k) E) (e d : k)
  (hP : (T.C • E).toAffine.Equation e d)
  (hT : 2 * d + (T.C • E).a₁ * e + (T.C • E).a₃ = 0)

/-- The Tate data of the graph character (unchanged). -/
abbrev tData : TemperedFundamentalGroups.TateObject.Data (canonicalValuationSubring k)
    (Genuine.orbifold E ℓ M false).R :=
  origData E ℓ M _ T.C T.π T.b₄ T.b₆ T.π_ne_zero T.π_mem T.a₁ T.a₂ T.a₃ T.a₄ T.a₆

/-- The coordinates of the generic point satisfy the equation of `C • E` in `R`. -/
theorem tData_equation :
    (tData E ℓ M T).y ^ 2 +
        algebraMap k (Genuine.orbifold E ℓ M false).R (T.C • E).a₁ * (tData E ℓ M T).x *
          (tData E ℓ M T).y +
        algebraMap k (Genuine.orbifold E ℓ M false).R (T.C • E).a₃ * (tData E ℓ M T).y =
      (tData E ℓ M T).x ^ 3 +
        algebraMap k (Genuine.orbifold E ℓ M false).R (T.C • E).a₂ * (tData E ℓ M T).x ^ 2 +
        algebraMap k (Genuine.orbifold E ℓ M false).R (T.C • E).a₄ * (tData E ℓ M T).x +
        algebraMap k (Genuine.orbifold E ℓ M false).R (T.C • E).a₆ :=
  vc_equation E T.C _ _ (coord_equation E (galoisData E ℓ M false).L
    (xG_yG_mem_geomField E ℓ M).1 (xG_yG_mem_geomField E ℓ M).2)

include hP hT in
/-- **The doubled-cover data on the ORIGINAL ring**: the Tate data of the graph character and the
two charts of the `2`-isogeny covering through the `2`-torsion point `(e, d)` of `C • E`. -/
def uqData : GateADoubleCover.UQDoubleData (canonicalValuationSubring k)
    (Genuine.orbifold E ℓ M false).R where
  toData := tData E ℓ M T
  f := sX e (tData E ℓ M T).x
  g := cof (T.C • E).toAffine e d (tData E ℓ M T).x
  yy := sY (T.C • E).toAffine e d (tData E ℓ M T).x (tData E ℓ M T).y
  two_unit := by
    have h : IsUnit (algebraMap k (Genuine.orbifold E ℓ M false).R 2) :=
      (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : k) ≠ 0)).map _
    rwa [map_ofNat] at h
  rel := chart_rel (T.C • E).toAffine e d _ _ two_ne_zero hP hT (tData_equation E ℓ M T)
  coprime := chart_coprime (T.C • E).toAffine e d _ hP hT

/-- A geometric point of `X'` over the generic point: `(a, b)` with `a² = f`, `b² = g`, `ab = y'`,
in the geometric-point field `Ω` of the ORIGINAL presentation. -/
theorem exists_point :
    ∃ a b : (Genuine.orbifold E ℓ M false).Ω,
      a ^ 2 = algebraMap (Genuine.orbifold E ℓ M false).R (Genuine.orbifold E ℓ M false).Ω
        (uqData E ℓ M T e d hP hT).f ∧
      b ^ 2 = algebraMap (Genuine.orbifold E ℓ M false).R (Genuine.orbifold E ℓ M false).Ω
        (uqData E ℓ M T e d hP hT).g ∧
      a * b = algebraMap (Genuine.orbifold E ℓ M false).R (Genuine.orbifold E ℓ M false).Ω
        (uqData E ℓ M T e d hP hT).yy := by
  haveI : IsAlgClosed (Genuine.orbifold E ℓ M false).Ω := inferInstanceAs (IsAlgClosed (Ω E))
  set F := algebraMap (Genuine.orbifold E ℓ M false).R (Genuine.orbifold E ℓ M false).Ω
    (uqData E ℓ M T e d hP hT).f
  set G := algebraMap (Genuine.orbifold E ℓ M false).R (Genuine.orbifold E ℓ M false).Ω
    (uqData E ℓ M T e d hP hT).g
  set Y := algebraMap (Genuine.orbifold E ℓ M false).R (Genuine.orbifold E ℓ M false).Ω
    (uqData E ℓ M T e d hP hT).yy
  have hrel : Y ^ 2 = F * G := by
    simp only [Y, F, G, ← map_pow, ← map_mul, (uqData E ℓ M T e d hP hT).rel]
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq F two_pos
  obtain ⟨b₀, hb₀⟩ := IsAlgClosed.exists_pow_nat_eq G two_pos
  by_cases hF : F = 0
  · have hY : Y = 0 := by
      have : Y ^ 2 = 0 := by rw [hrel, hF, zero_mul]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine ⟨0, b₀, by rw [hF]; ring, hb₀, by rw [hY]; ring⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      exact hF (by rw [← ha]; ring)
    refine ⟨a, Y / a, ha, ?_, by field_simp⟩
    rw [div_pow, hrel, ha]
    field_simp

/-- **`Π_Ÿ` on a presentation equal to the original one.** -/
def presPiYddot (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    Subgroup Y.canonicalTemperedPi1 := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact GateADoubleCover.piYddot (A := (Genuine.orbifold E ℓ M false).A)
    (uqData E ℓ M T e d hP hT) _ _
    (exists_point E ℓ M T e d hP hT).choose
    (exists_point E ℓ M T e d hP hT).choose_spec.choose
    (exists_point E ℓ M T e d hP hT).choose_spec.choose_spec.1
    (exists_point E ℓ M T e d hP hT).choose_spec.choose_spec.2.1
    (exists_point E ℓ M T e d hP hT).choose_spec.choose_spec.2.2

/-- **`Π_Ÿ ⊆ Π_Y`**: the doubled subgroup lies in the kernel of the deck character. -/
theorem presPiYddot_le (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    presPiYddot E ℓ M T e d hP hT Y hY ≤ (presCharacter E ℓ M T Y hY).ker := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact GateADoubleCover.piYddot_le_ker_character (A := (Genuine.orbifold E ℓ M false).A)
    (uqData E ℓ M T e d hP hT) _ _ _ _ _ _ _

/-- `Π_Ÿ` is open. -/
theorem presPiYddot_isOpen (Y : AffineOrbifold k) (hY : Y = Genuine.orbifold E ℓ M false) :
    IsOpen (presPiYddot E ℓ M T e d hP hT Y hY : Set Y.canonicalTemperedPi1) := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact GateADoubleCover.isOpen_piYddot (A := (Genuine.orbifold E ℓ M false).A)
    (uqData E ℓ M T e d hP hT) _ _ _ _ _ _ _

/-- `[Π_Y : Π_Ÿ] ≤ 2`. -/
theorem presPiYddot_relIndex_le_two (Y : AffineOrbifold k)
    (hY : Y = Genuine.orbifold E ℓ M false) :
    (presPiYddot E ℓ M T e d hP hT Y hY).relIndex (presCharacter E ℓ M T Y hY).ker ≤ 2 := by
  subst hY
  haveI : Subsingleton (Genuine.orbifold E ℓ M false).A := pmFalse_subsingleton E ℓ M
  haveI : IsDomain (Genuine.orbifold E ℓ M false).R :=
    inferInstanceAs (IsDomain (galoisData E ℓ M false).R)
  exact GateADoubleCover.relIndex_le_two (A := (Genuine.orbifold E ℓ M false).A)
    (uqData E ℓ M T e d hP hT) _ _ _ _ _ _ _

end Generic

/-! ### The ORIGINAL instance -/

section Original
open TemperedFundamentalGroups NumberField WeierstrassCurve TateCurvesTheta
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints GateATateModel
attribute [local instance low] Classical.propDecidable

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
variable (z : rootFiber D htwo (D.V.sectFin w))

include hw in
/-- The residue characteristic is tame at the original place. -/
theorem tame : TameResidueChar (K h27 D w) :=
  ⟨norm_two h27 D w (D.V.isBadPlace_sectFin hw), twelve_ne_zero' h27 D w⟩

/-- `√q = z^ℓ` as a Tate parameter. -/
def rootParam : TateParameter (K h27 D w) where
  q := z.val ^ D.ℓ
  norm_lt_one := by
    have hq : ((z.val ^ D.ℓ : (K h27 D w)ˣ) : K h27 D w) ^ 2 =
        ((tateParam h27 D w hw).q : K h27 D w) := by
      rw [tateParameter_eq_root_pow h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z,
        Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
    have h1 := (tateParam h27 D w hw).norm_lt_one
    rw [← hq, norm_pow] at h1
    by_contra h
    have : 1 ≤ ‖((z.val ^ D.ℓ : (K h27 D w)ˣ) : K h27 D w)‖ ^ 2 := one_le_pow₀ (not_lt.1 h)
    linarith

theorem rootParam_sq : (rootParam h27 D htwo w hw z).q ^ 2 = (tateParam h27 D w hw).q := by
  apply Units.ext
  change ((z.val ^ D.ℓ : (K h27 D w)ˣ) : K h27 D w) ^ 2 = _
  rw [tateParameter_eq_root_pow h27 D htwo w hw (D.V.isBadPlace_sectFin hw) z,
    Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]

/-- The `2`-torsion point `√q` of the ORIGINAL Tate curve, on the original model `C • E`. -/
theorem twoTorsion_equation :
    ((originalTateForm h27 D htwo w hw z).C • (localCurve h27 D w).E).toAffine.Equation
      ((tateParam h27 D w hw).X (rootParam h27 D htwo w hw z).q)
      ((tateParam h27 D w hw).Y (rootParam h27 D htwo w hw z).q) := by
  rw [originalTateForm_C, modelChange_smul]
  exact ActualTateCurveMaps.selectedPoint_equation _ _ (tame h27 D w hw)
    (rootParam_sq h27 D htwo w hw z)

theorem twoTorsion_neg :
    2 * (tateParam h27 D w hw).Y (rootParam h27 D htwo w hw z).q +
        ((originalTateForm h27 D htwo w hw z).C • (localCurve h27 D w).E).a₁ *
          (tateParam h27 D w hw).X (rootParam h27 D htwo w hw z).q +
        ((originalTateForm h27 D htwo w hw z).C • (localCurve h27 D w).E).a₃ = 0 := by
  rw [originalTateForm_C, modelChange_smul]
  exact ActualTateCurveMaps.selectedPoint_coordinates _ _ (tame h27 D w hw)
    (rootParam_sq h27 D htwo w hw z)

/-- **The doubled source subgroup `Π_Ÿ` on the ORIGINAL `Π_X`.** -/
def doubledSubgroup : Subgroup (PiX h27 D w) :=
  presPiYddot (localCurve h27 D w).E (localCurve h27 D w).level (localCurve h27 D w).M
    (originalTateForm h27 D htwo w hw z) _ _ (twoTorsion_equation h27 D htwo w hw z)
    (twoTorsion_neg h27 D htwo w hw z) _ (nativeAffine_eq h27 D w)

/-- **`Π_Ÿ ⊆ Π_Y = ker C`** for the graph character `C` of `GateAGraphCharacter`. -/
theorem doubledSubgroup_le :
    doubledSubgroup h27 D htwo w hw z ≤ (graphCharacter h27 D htwo w hw z).character.ker := by
  rw [graphCharacter_ker]
  exact presPiYddot_le _ _ _ _ _ _ _ _ _ _

theorem doubledSubgroup_isOpen :
    IsOpen (doubledSubgroup h27 D htwo w hw z : Set (PiX h27 D w)) :=
  presPiYddot_isOpen _ _ _ _ _ _ _ _ _ _

/-- **Premise `H`**: the doubled subgroup as a subgroup of `PiY C`. -/
def doubledH : Subgroup (PiY h27 D w (graphCharacter h27 D htwo w hw z)) :=
  (doubledSubgroup h27 D htwo w hw z).subgroupOf (graphCharacter h27 D htwo w hw z).character.ker

theorem doubledH_relIndex_le_two :
    (doubledSubgroup h27 D htwo w hw z).relIndex
      (graphCharacter h27 D htwo w hw z).character.ker ≤ 2 := by
  rw [graphCharacter_ker]
  exact presPiYddot_relIndex_le_two _ _ _ _ _ _ _ _ _ _

end Original

end Iut.SourceFaithful.GateADoubleOriginal

#print axioms Iut.SourceFaithful.GateADoubleOriginal.doubledH
#print axioms Iut.SourceFaithful.GateADoubleOriginal.doubledSubgroup_le
#print axioms Iut.SourceFaithful.GateADoubleOriginal.doubledH_relIndex_le_two
