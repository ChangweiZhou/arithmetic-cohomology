import RequestProject.Parshin.CuspStress.Algebra

/-! Jacobian and Taylor certificates for actual cusp-pencil chart polynomials.
The word singular below denotes their explicit Jacobian zero locus.  No scheme
smoothness, stable replacement, or integral canonical lattice is postulated. -/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CuspStress
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def affine (s x y : K) : K := plane s x y 1
def affineDx (s x y : K) : K := 2*(x-y^2)-s*fp x
def affineDy (x y : K) : K := -4*y*(x-y^2)
def affineXSlice (s y : K) : K[X] := (X-C (y^2))^2-C s*fPoly
def affineYSlice (s x : K) : K[X] := (C x-X^2)^2-C (s*f x)

lemma affine_formula (s x y : K) : affine s x y=(x-y^2)^2-s*f x := by
  unfold affine plane conic
  rw [binary_affine]
  simp
lemma affineXSlice_eval (s x y : K) : (affineXSlice s y).eval x=affine s x y := by
  rw [affine_formula]
  simp [affineXSlice,fPoly_eval]
lemma affineYSlice_eval (s x y : K) : (affineYSlice s x).eval y=affine s x y := by
  rw [affine_formula]
  simp [affineYSlice]
lemma affineXSlice_derivative (s x y : K) :
    (affineXSlice s y).derivative.eval x=affineDx s x y := by
  simp [affineXSlice,affineDx,derivative_mul,derivative_pow,fPoly_derivative]
lemma affineYSlice_derivative (s x y : K) :
    (affineYSlice s x).derivative.eval y=affineDy x y := by
  simp [affineYSlice,affineDy,derivative_mul,derivative_pow]
  ring

/-- The affine hyperelliptic central chart U²=f0(y²,1) has no Jacobian zeros. -/
theorem central_weighted_chart_no_singularity (y u : K) :
    ¬(u^2=(branchPoly : K[X]).eval y ∧ 2*u=0 ∧
      (branchPoly : K[X]).derivative.eval y=0) := by
  rintro ⟨hf,hu,hy⟩
  have huo : u=0 := (mul_eq_zero.mp hu).resolve_left (by norm_num)
  have hbo : (branchPoly : K[X]).eval y=0 := by simpa [huo] using hf.symm
  have hn := (branch_separable : (branchPoly : K[X]).Separable).eval₂_derivative_ne_zero
    (RingHom.id K) (show (branchPoly : K[X]).eval₂ (RingHom.id K) y=0 by
      simpa using hbo)
  exact hn (by simpa using hy)

/-- No branch point of f0|q=0 lies on the missing Z=0 conic chart. -/
theorem conic_branch_infinity_exclusion (x y : K) (hxy : x≠0 ∨ y≠0)
    (hq : conic x y 0=0) : binary x 0≠0 := by
  have hyo : y=0 := by
    dsimp [conic] at hq
    exact eq_zero_of_pow_eq_zero (show y^2=0 by simpa using hq)
  have hxo : x≠0 := by simpa [hyo] using hxy
  simpa [binary] using pow_ne_zero 4 hxo

/-- All finite singularities for s nonzero lie on y=0 and satisfy the displayed
critical-root and parameter equations. -/
theorem affine_singular_iff (s x y : K) (hs : s≠0) :
    (affine s x y=0 ∧ affineDx s x y=0 ∧ affineDy x y=0) ↔
      (y=0 ∧ critical x=0 ∧ 36*s=1-x) := by
  constructor
  · rintro ⟨hf,hx,hy⟩
    have hyp : y*(x-y^2)=0 := by
      exact (mul_eq_zero.mp (show (-4 : K)*(y*(x-y^2))=0 by
        simpa [affineDy,mul_assoc] using hy)).resolve_left (by norm_num)
    have hy0 : y=0 := by
      rcases mul_eq_zero.mp hyp with h | h
      · exact h
      · have hf0 : f x=0 := by
          rw [affine_formula,h] at hf
          have hh : (-s)*f x=0 := by simpa using hf
          exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hs)
        have hfp0 : fp x=0 := by
          dsimp [affineDx] at hx
          rw [h] at hx
          have hh : (-s)*fp x=0 := by simpa using hx
          exact (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hs)
        exact False.elim (binary_no_repeated_root x ⟨hf0,hfp0⟩)
    subst y
    have hh : h s x=0 := by simpa [affine_formula,h] using hf
    have hd : hp s x=0 := by simpa [affineDx,hp] using hx
    exact ⟨rfl,(critical_roots s x hs).mp ⟨hh,hd⟩⟩
  · rintro ⟨rfl,hc,hp⟩
    have hh := (critical_roots s x hs).mpr ⟨hc,hp⟩
    exact ⟨by simpa [affine_formula,h] using hh.1,
      by simpa [affineDx,hp] using hh.2,by simp [affineDy]⟩

lemma affine_singular_parameter (s x y : K) (hs : s≠0)
    (hf : affine s x y=0) (hx : affineDx s x y=0) (hy : affineDy x y=0) :
    432*s^2=1 := by
  obtain ⟨_,hc,hp⟩ := (affine_singular_iff s x y hs).mp ⟨hf,hx,hy⟩
  exact singular_parameter s x hc hp

/-- For every nonzero parameter there is exactly the displayed finite
Jacobian zero, and it occurs precisely when 432s²=1. -/
theorem affine_singular_point_iff (s x y : K) (hs : s≠0) :
    (affine s x y=0 ∧ affineDx s x y=0 ∧ affineDy x y=0) ↔
      (y=0 ∧ x=1-36*s ∧ 432*s^2=1) := by
  rw [affine_singular_iff s x y hs]
  constructor
  · rintro ⟨hy,hc,hp⟩
    exact ⟨hy,by linear_combination hp,singular_parameter s x hc hp⟩
  · rintro ⟨hy,rfl,hp⟩
    refine ⟨hy,?_,?_⟩
    · dsimp [critical]
      linear_combination 3*hp
    · ring

theorem affine_singular_parameter_iff (s : K) (hs : s≠0) :
    (∃ x y : K, affine s x y=0 ∧ affineDx s x y=0 ∧ affineDy x y=0) ↔
      432*s^2=1 := by
  constructor
  · rintro ⟨x,y,hf,hx,hy⟩
    exact affine_singular_parameter s x y hs hf hx hy
  · intro hp
    exact ⟨1-36*s,0,(affine_singular_point_iff s (1-36*s) 0 hs).mpr ⟨rfl,rfl,hp⟩⟩

def homogeneousDx (s x y z : K) : K :=
  2*z*(x*z-y^2)-s*(4*x^3-24*x^2*z-16*z^3)
def homogeneousDy (x y z : K) : K := -4*y*(x*z-y^2)
def homogeneousDz (s x y z : K) : K :=
  2*x*(x*z-y^2)-s*(-8*x^3-48*x*z^2-16*z^3)
def homogeneousXSlice (s y z : K) : K[X] :=
  (X*C z-C (y^2))^2-C s*(X^4-8*X^3*C z-16*X*C (z^3)-4*C (z^4))
def homogeneousYSlice (s x z : K) : K[X] :=
  (C (x*z)-X^2)^2-C (s*binary x z)
def homogeneousZSlice (s x y : K) : K[X] :=
  (C x*X-C (y^2))^2-C s*(C (x^4)-8*C (x^3)*X-16*C x*X^3-4*X^4)

lemma homogeneousXSlice_eval (s x y z : K) :
    (homogeneousXSlice s y z).eval x=plane s x y z := by
  unfold plane conic
  rw [binary_expansion]
  simp [homogeneousXSlice]
  ring
lemma homogeneousYSlice_eval (s x y z : K) :
    (homogeneousYSlice s x z).eval y=plane s x y z := by
  simp [homogeneousYSlice,plane,conic]
lemma homogeneousZSlice_eval (s x y z : K) :
    (homogeneousZSlice s x y).eval z=plane s x y z := by
  unfold plane conic
  rw [binary_expansion]
  simp [homogeneousZSlice]

lemma homogeneousXSlice_derivative (s x y z : K) :
    (homogeneousXSlice s y z).derivative.eval x=homogeneousDx s x y z := by
  simp [homogeneousXSlice,homogeneousDx,derivative_mul,derivative_pow]
  <;> ring
lemma homogeneousYSlice_derivative (s x y z : K) :
    (homogeneousYSlice s x z).derivative.eval y=homogeneousDy x y z := by
  simp [homogeneousYSlice,homogeneousDy,derivative_mul,derivative_pow]
  <;> ring
lemma homogeneousZSlice_derivative (s x y z : K) :
    (homogeneousZSlice s x y).derivative.eval z=homogeneousDz s x y z := by
  simp [homogeneousZSlice,homogeneousDz,derivative_mul,derivative_pow]
  <;> ring

/-- The line Z=0 has no projective Jacobian zeros at a nonzero parameter. -/
theorem no_singularity_on_Z_zero (s x y : K) (hs : s≠0)
    (hne : x≠0 ∨ y≠0) :
    ¬(homogeneousDx s x y 0=0 ∧ homogeneousDy x y 0=0) := by
  rintro ⟨hx,hy⟩
  have hx0 : x=0 := by
    have hh : (-4*s)*x^3=0 := by simpa [homogeneousDx] using hx
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (by norm_num) hs))
  have hy0 : y=0 := by
    have hh : (4 : K)*y^3=0 := by simpa [homogeneousDy] using hy
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  simp [hx0,hy0] at hne

lemma homogeneous_euler (s x y z : K) :
    4*plane s x y z=x*homogeneousDx s x y z+
      y*homogeneousDy x y z+z*homogeneousDz s x y z := by
  unfold plane conic homogeneousDx homogeneousDy homogeneousDz
  rw [binary_expansion]
  ring

lemma Z_chart_equation (s x y z : K) (hz : z≠0) :
    plane s x y z=z^4*affine s (x/z) (y/z) := by
  rw [affine_formula]
  unfold plane conic f
  rw [binary_expansion]
  field_simp [hz]
  <;> ring
lemma Z_chart_Dx (s x y z : K) (hz : z≠0) :
    homogeneousDx s x y z=z^3*affineDx s (x/z) (y/z) := by
  unfold homogeneousDx affineDx fp
  field_simp [hz]
  <;> ring
lemma Z_chart_Dy (x y z : K) (hz : z≠0) :
    homogeneousDy x y z=z^3*affineDy (x/z) (y/z) := by
  unfold homogeneousDy affineDy
  field_simp [hz]
  <;> ring

def projectiveJacobianZero (s x y z : K) : Prop :=
  (x≠0 ∨ y≠0 ∨ z≠0) ∧ plane s x y z=0 ∧
    homogeneousDx s x y z=0 ∧ homogeneousDy x y z=0 ∧ homogeneousDz s x y z=0

/-- Complete projective homogeneous Jacobian classification.  No missing
point at Z=0 is hidden in an affine resultant or saturation convention. -/
theorem projective_jacobian_iff (s x y z : K) (hs : s≠0) :
    projectiveJacobianZero s x y z ↔
      (z≠0 ∧ y=0 ∧ x/z=1-36*s ∧ 432*s^2=1) := by
  constructor
  · rintro ⟨hne,hf,hx,hy,_⟩
    have hz : z≠0 := by
      intro hz
      subst z
      have hxy : x≠0 ∨ y≠0 := by simpa using hne
      exact no_singularity_on_Z_zero s x y hs hxy ⟨hx,hy⟩
    have hfa : affine s (x/z) (y/z)=0 := by
      rw [Z_chart_equation s x y z hz] at hf
      exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 4 hz)
    have hxa : affineDx s (x/z) (y/z)=0 := by
      rw [Z_chart_Dx s x y z hz] at hx
      exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero 3 hz)
    have hya : affineDy (x/z) (y/z)=0 := by
      rw [Z_chart_Dy x y z hz] at hy
      exact (mul_eq_zero.mp hy).resolve_left (pow_ne_zero 3 hz)
    obtain ⟨hyo,hxo,hso⟩ := (affine_singular_point_iff s (x/z) (y/z) hs).mp ⟨hfa,hxa,hya⟩
    exact ⟨hz,(div_eq_zero_iff).mp hyo |>.resolve_right hz,hxo,hso⟩
  · rintro ⟨hz,rfl,hx,hp⟩
    have hh := (affine_singular_point_iff s (x/z) (0/z) hs).mpr ⟨by simp,hx,hp⟩
    have hf : plane s x 0 z=0 := by rw [Z_chart_equation s x 0 z hz,hh.1]; simp
    have hd : homogeneousDx s x 0 z=0 := by rw [Z_chart_Dx s x 0 z hz,hh.2.1]; simp
    have hy : homogeneousDy x 0 z=0 := by rw [Z_chart_Dy x 0 z hz,hh.2.2]; simp
    have he := homogeneous_euler s x 0 z
    rw [hf,hd,hy] at he
    have hdz : homogeneousDz s x 0 z=0 := by
      have hzprod : z*homogeneousDz s x 0 z=0 := by simpa using he.symm
      exact (mul_eq_zero.mp hzprod).resolve_left hz
    exact ⟨Or.inr (Or.inr hz),hf,hd,hy,hdz⟩

theorem projective_singular_parameters (a : K) (ha : a≠0) :
    (∃ x y z : K, projectiveJacobianZero (a^2) x y z) ↔ 432*a^4=1 := by
  constructor
  · rintro ⟨x,y,z,h⟩
    have hp := ((projective_jacobian_iff (a^2) x y z (pow_ne_zero 2 ha)).mp h).2.2.2
    convert hp using 1 <;> ring
  · intro hp
    refine ⟨1-36*a^2,0,1,?_⟩
    apply (projective_jacobian_iff (a^2) (1-36*a^2) 0 1 (pow_ne_zero 2 ha)).mpr
    exact ⟨one_ne_zero,rfl,by simp,by convert hp using 1 <;> ring⟩

/-- Exact A2 central Taylor polynomial, before any formal coordinate change. -/
theorem cusp_centered_expansion (s beta u y : K)
    (hb : critical beta=0) (hs : 36*s=1-beta) :
    affine s (beta+u) y=
      -s*u^4+(8*s-4*s*beta)*u^3-2*beta*y^2-2*u*y^2+y^4 := by
  rw [affine_formula]
  have hh := triple_root_factorization s beta (beta+u) hb hs
  dsimp [h] at hh
  linear_combination hh

lemma critical_nonzero (beta : K) (hb : critical beta=0) : beta≠0 := by
  intro h
  subst beta
  norm_num [critical] at hb

/-- Both the quadratic y coefficient and the cubic u coefficient are nonzero.
This certifies the plane cusp's tangent data, not its stable replacement. -/
theorem cusp_leading_coefficients (s beta : K) (hs0 : s≠0)
    (hb : critical beta=0) :
    (-2*beta≠0) ∧ (8*s-4*s*beta≠0) := by
  refine ⟨mul_ne_zero (by norm_num) (critical_nonzero beta hb),?_⟩
  intro he
  have hb2 : beta=2 := by
    have hm : (-4*s)*(beta-2)=0 := by linear_combination he
    have hc := (mul_eq_zero.mp hm).resolve_left
      (mul_ne_zero (by norm_num) hs0)
    linear_combination hc
  subst beta
  norm_num [critical] at hb

lemma cusp_parameter_transverse (s beta : K) (hs0 : s≠0)
    (hb : critical beta=0) (hs : 36*s=1-beta) : f beta≠0 := by
  intro hf
  have hh := ((critical_roots s beta hs0).mpr ⟨hb,hs⟩).1
  dsimp [h] at hh
  rw [hf] at hh
  have hz : beta=0 := eq_zero_of_pow_eq_zero (show beta^2=0 by simpa using hh)
  exact critical_nonzero beta hb hz

/-- Actual two-variable unfolding; its parameter coefficient at the origin is
nonzero by cusp_parameter_transverse. -/
theorem cusp_transverse_expansion (s e beta u y : K)
    (hb : critical beta=0) (hs : 36*s=1-beta) :
    affine (s+e) (beta+u) y=
      -s*u^4+(8*s-4*s*beta)*u^3-2*beta*y^2-2*u*y^2+y^4-e*f (beta+u) := by
  have hh := cusp_centered_expansion s beta u y hb hs
  rw [affine_formula] at hh ⊢
  linear_combination hh

def aParameterSlice (beta : K) : K[X] := C (beta^2)-X^2*C (f beta)

lemma aParameterSlice_eval (a beta : K) :
    (aParameterSlice beta).eval a=affine (a^2) beta 0 := by
  rw [affine_formula]
  simp [aParameterSlice]
  ring

/-- Transversality holds for the actual a-parameter as well as s=a²; it is
verified using the derivative of the restricted pencil equation. -/
theorem a_parameter_transverse (a beta : K) (ha : a≠0)
    (hb : critical beta=0) (hs : 36*a^2=1-beta) :
    (aParameterSlice beta).derivative.eval a≠0 := by
  have hf := cusp_parameter_transverse (a^2) beta (pow_ne_zero 2 ha) hb hs
  have hd : (aParameterSlice beta).derivative.eval a= -2*a*f beta := by
    simp [aParameterSlice,derivative_mul,derivative_pow]
    ring
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hf

def normalizationA (s t : K) : K := t^4-s
def normalizationB (beta t : K) : K := (4-beta)/9-2*t^2
def normalizationC (beta t : K) : K := -2*beta*t^2
def normalizationDiscriminant (beta t : K) : K :=
  8*beta*t^6+4*t^4+(2/3)*(beta-2)*t^2+2*(3-beta)/27

/-- The blow-up substitution gives a concrete quadratic equation after
removing u².  Global normalization and genus are not inferred from this alone. -/
theorem cusp_blowup_polynomial (s beta u t : K)
    (hb : critical beta=0) (hs : 36*s=1-beta) :
    affine s (beta+u) (t*u)=
      u^2*(normalizationA s t*u^2+normalizationB beta t*u+
        normalizationC beta t) := by
  rw [cusp_centered_expansion s beta u (t*u) hb hs]
  have hsx : s*beta=s-1/12 := by
    dsimp [critical] at hb
    linear_combination (beta-1)/36*hs-1/36*hb
  unfold normalizationA normalizationB normalizationC
  linear_combination -4*u^3*hsx+u^3/9*hs

theorem cusp_normalization_discriminant (s beta t : K)
    (hb : critical beta=0) (hs : 36*s=1-beta) :
    (normalizationB beta t)^2-4*normalizationA s t*normalizationC beta t=
      normalizationDiscriminant beta t := by
  have hsx : s*beta=s-1/12 := by
    dsimp [critical] at hb
    linear_combination (beta-1)/36*hs-1/36*hb
  dsimp [critical] at hb
  unfold normalizationA normalizationB normalizationC normalizationDiscriminant
  linear_combination hb/81-8*t^2*hsx-2*t^2/9*hs

lemma normalization_at_attachment (beta : K) (hb : critical beta=0) :
    normalizationDiscriminant beta 0=((4-beta)/9)^2 ∧
    normalizationDiscriminant beta 0≠0 := by
  have hc : (4-beta : K)≠0 := by
    intro hz
    have he : beta=4 := by linear_combination -hz
    subst beta
    norm_num [critical] at hb
  constructor
  · dsimp [normalizationDiscriminant,critical] at *
    linear_combination -hb/81
  · rw [show normalizationDiscriminant beta 0=((4-beta)/9)^2 by
      dsimp [normalizationDiscriminant,critical] at *
      linear_combination -hb/81]
    exact pow_ne_zero 2 (div_ne_zero hc (by norm_num))

def infinity (x v z : K) : K := v^4-binary x z
def infinityDx (x z : K) : K := -(4*x^3-24*x^2*z-16*z^3)
def infinityDv (v : K) : K := 4*v^3
def infinityXSlice (v z : K) : K[X] :=
  C (v^4)-(X^4-8*X^3*C z-16*X*C (z^3)-4*C (z^4))
def infinityVSlice (x z : K) : K[X] := X^4-C (binary x z)

lemma infinityXSlice_derivative (x v z : K) :
    (infinityXSlice v z).derivative.eval x=infinityDx x z := by
  simp [infinityXSlice,infinityDx,derivative_mul,derivative_pow]
  <;> ring
lemma infinityVSlice_derivative (x v z : K) :
    (infinityVSlice x z).derivative.eval v=infinityDv v := by
  simp [infinityVSlice,infinityDv,derivative_pow]

lemma homogeneous_binary_bezout (x z : K) :
    (-8*x^2+52*x*z-20*z^2)*binary x z+
      (2*x^3-17*x^2*z+7*x*z^2-22*z^3)*(4*x^3-24*x^2*z-16*z^3)=432*z^6 := by
  rw [binary_expansion]
  ring

/-- Every homogeneous Jacobian zero of V⁴=f0(X,Z) is the irrelevant origin.
The certificate is independent of identifying this curve with a Fermat curve. -/
theorem infinity_jacobian_origin (x v z : K)
    (hf : infinity x v z=0) (hx : infinityDx x z=0) (hv : infinityDv v=0) :
    x=0 ∧ v=0 ∧ z=0 := by
  have hv0 : v=0 := by
    dsimp [infinityDv] at hv
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hv).resolve_left (by norm_num))
  have hf0 : binary x z=0 := by
    dsimp [infinity] at hf
    rw [hv0] at hf
    simpa using hf
  have hx0 : 4*x^3-24*x^2*z-16*z^3=0 := by
    dsimp [infinityDx] at hx
    exact neg_eq_zero.mp hx
  have hc := homogeneous_binary_bezout x z
  rw [hf0,hx0] at hc
  have hz0 : z=0 := by
    have hh : (432 : K)*z^6=0 := by simpa using hc.symm
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  rw [hz0] at hx0
  have hxo : x=0 := by
    have hh : (4 : K)*x^3=0 := by simpa using hx0
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  exact ⟨hxo,hv0,hz0⟩

theorem infinity_no_projective_singularity (x v z : K)
    (hne : x≠0 ∨ v≠0 ∨ z≠0) :
    ¬(infinity x v z=0 ∧ infinityDx x z=0 ∧ infinityDv v=0) := by
  rintro ⟨hf,hx,hv⟩
  obtain ⟨hx0,hv0,hz0⟩ := infinity_jacobian_origin x v z hf hx hv
  simp [hx0,hv0,hz0] at hne

end ArithCoh.Parshin.CuspStress
