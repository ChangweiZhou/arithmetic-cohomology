import WeierstrassTwoTorsionNormalization
import QuadraticCoverFibres

/-!
A finite étale double cover on the original affine curve E minus O,
without imposing a₁=a₃=a₆=0 on its given Weierstrass equation.
For a selected rational two-torsion point (e,d), put
  u = x-e, v = y-d+(a₁/2)u,
  A = a₂+3e+(a₁/2)², B = a₄+2ea₂+3e²-a₁d.
The actual coordinate-ring equation gives v²=u(u²+Au+B).
Ellipticity and the two-torsion condition give B≠0. Thus the two charts
cover the original affine base, including (e,d). The u-chart is precisely
the invertible-square-root chart used by the restricted Kummer cover.

No Tate-uniformization identification, infinite covering structure sheaf,
theta-root tower, or Corollary 3.12 is asserted by this construction.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace Iut.SourceFaithful.ActualTwoTorsionCover

universe u v
variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K) (e d : K)

abbrev Base := ActualWeierstrassCover.Base W

def shiftedX : Base W := ActualWeierstrassCover.x W - algebraMap K (Base W) e
def shiftedY : Base W := ActualWeierstrassCover.y W - algebraMap K (Base W) d +
  algebraMap K (Base W) (W.a₁ / 2) * shiftedX W e
def A : K := W.a₂ + 3 * e + (W.a₁ / 2) ^ 2
def B : K := W.a₄ + 2 * e * W.a₂ + 3 * e ^ 2 - W.a₁ * d
def cofactor : Base W := shiftedX W e ^ 2 + algebraMap K (Base W) (A W e) * shiftedX W e +
  algebraMap K (Base W) (B W e d)

lemma normalized_a4 (hT : 2 * d + W.a₁ * e + W.a₃ = 0) :
    (WeierstrassTwoTorsionNormalization.normalized W e d).a₄ = B W e d := by
  simp only [WeierstrassTwoTorsionNormalization.normalized,
    WeierstrassCurve.variableChange_a₄, WeierstrassTwoTorsionNormalization.change,
    inv_one, Units.val_one, one_pow, one_mul, B]
  linear_combination (W.a₁ / 2) * hT

lemma B_ne_zero [W.IsElliptic] (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) : B W e d ≠ 0 := by
  rw [← normalized_a4 W e d hT]
  exact WeierstrassTwoTorsionNormalization.a4_ne_zero W e d hP hT

/-- The factorization is proved in the original curve's coordinate ring. -/
lemma curve_relation (h2 : (2 : K) ≠ 0) (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) :
    shiftedY W e d ^ 2 = shiftedX W e * cofactor W e d := by
  have he := ActualWeierstrassCover.coordinate_equation W
  have hp := congrArg (algebraMap K (Base W))
    ((WeierstrassCurve.Affine.equation_iff e d).mp hP)
  have ht := congrArg (algebraMap K (Base W)) hT
  have hk : (2 : K) * (W.a₁ / 2) = W.a₁ := by field_simp [h2]
  have hk' := congrArg (algebraMap K (Base W)) hk
  simp only [map_add, map_mul, map_pow, map_zero, map_ofNat] at hp ht hk'
  dsimp only [shiftedY, shiftedX, cofactor, A, B]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination he - hp -
    (ActualWeierstrassCover.y W - algebraMap K (Base W) d) * ht +
    (ActualWeierstrassCover.x W - algebraMap K (Base W) e) *
      (ActualWeierstrassCover.y W - algebraMap K (Base W) d) * hk'

lemma charts_cover [W.IsElliptic] (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) :
    IsCoprime (shiftedX W e) (cofactor W e d) := by
  let b := algebraMap K (Base W) (B W e d)⁻¹
  have hb : b * algebraMap K (Base W) (B W e d) = 1 := by
    dsimp only [b]
    rw [← map_mul, inv_mul_cancel₀ (B_ne_zero W e d hP hT), map_one]
  refine ⟨-b * (shiftedX W e + algebraMap K (Base W) (A W e)), b, ?_⟩
  dsimp only [cofactor]
  linear_combination hb

abbrev Cover := UnramifiedQuadraticCover.Cover (shiftedX W e) (cofactor W e d) (shiftedY W e d)

instance finite : Module.Finite (Base W) (Cover W e d) := inferInstance

lemma etale [W.IsElliptic] (h2 : (2 : K) ≠ 0) (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) : Algebra.Etale (Base W) (Cover W e d) := by
  apply UnramifiedQuadraticCover.etale
  · simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (algebraMap K (Base W))
  · exact curve_relation W e d h2 hP hT
  · exact charts_cover W e d hP hT

def involution : Cover W e d ≃ₐ[Base W] Cover W e d :=
  UnramifiedQuadraticCover.involution _ _ _

lemma geometric_fibre_exactly_two [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hP : W.Equation e d) (hT : 2 * d + W.a₁ * e + W.a₃ = 0)
    (Ω : Type v) [Field Ω] [IsAlgClosed Ω] [Algebra (Base W) Ω] :
    ∃ φ ψ : Cover W e d →ₐ[Base W] Ω, φ ≠ ψ ∧ ∀ χ, χ = φ ∨ χ = ψ := by
  apply UnramifiedQuadraticCover.fibre_exactly_two
    (shiftedX W e) (cofactor W e d) (shiftedY W e d)
    (curve_relation W e d h2 hP hT) (charts_cover W e d hP hT)
  have hu : IsUnit (2 : Base W) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr h2).map (algebraMap K (Base W))
  have hΩ : IsUnit (2 : Ω) := by simpa only [map_ofNat] using hu.map (algebraMap (Base W) Ω)
  exact hΩ.ne_zero

def selectedPoint (hP : W.Equation e d) : Base W →ₐ[K] K :=
  AdjoinRoot.liftAlgHom W.polynomial (aeval e) d (by
    simp only [WeierstrassCurve.Affine.polynomial, eval₂_sub, eval₂_add,
      eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simpa only [AlgHom.coe_toRingHom, RingHom.coe_coe, map_add, map_mul,
      map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      add_mul, add_assoc] using (WeierstrassCurve.Affine.equation_iff' e d).mp hP)

@[simp] lemma selectedPoint_shiftedX (hP : W.Equation e d) :
    selectedPoint W e d hP (shiftedX W e) = 0 := by
  simp [selectedPoint, shiftedX, ActualWeierstrassCover.x]

@[simp] lemma selectedPoint_shiftedY (hP : W.Equation e d) :
    selectedPoint W e d hP (shiftedY W e d) = 0 := by
  simp [shiftedY, selectedPoint, ActualWeierstrassCover.y,
    shiftedX, ActualWeierstrassCover.x]

@[simp] lemma selectedPoint_cofactor (hP : W.Equation e d) :
    selectedPoint W e d hP (cofactor W e d) = B W e d := by simp [cofactor]

/-- The formerly excluded point lies in the second chart of the cover. -/
lemma selectedPoint_in_second_chart [W.IsElliptic] (hP : W.Equation e d)
    (hT : 2 * d + W.a₁ * e + W.a₃ = 0) :
    IsUnit (selectedPoint W e d hP (cofactor W e d)) := by
  rw [selectedPoint_cofactor]
  exact isUnit_iff_ne_zero.mpr (B_ne_zero W e d hP hT)

end Iut.SourceFaithful.ActualTwoTorsionCover
