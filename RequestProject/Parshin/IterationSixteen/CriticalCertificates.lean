import RequestProject.Parshin.IterationSixteen.FixedParameter

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationThirteen IterationFifteen
variable {R : Type*} [CommRing R]

/-! Integral ideal-combination certificates for the actual affine Jacobian.
Their coefficients are generated over finite fields; every resulting
identity is checked universally in commutative rings by Lean. -/

def jacobian7_0A (x y : R) : R := (-1) + (1) * y + (-2) * y^2 + (-2) * x * y + (3) * x * y^2 + (1) * x^2 + (-3) * x^2 * y
def jacobian7_0B (x y : R) : R := (1) + (-3) * y + (-1) * y^2 + (-1) * x + (-2) * x * y + (-1) * x * y^2 + (-3) * x^2 * y + (1) * x^2 * y^2 + (-2) * x^3 + (-1) * x^3 * y
def jacobian7_0C (x y : R) : R := (-1) + (-2) * y^2 + (-3) * y^3 + (2) * x + (3) * x * y + (-3) * x * y^2 + (1) * x * y^3 + (2) * x^2 + (3) * x^2 * y + (-1) * x^2 * y^2
def jacobian7_0Error (x y : R) : R := (-1) * y^5 + (-2) * y^6 + (2868) * x * y^2 + (-8595) * x * y^3 + (-2863) * x * y^4 + (-2) * x * y^5 + (1) * x * y^6 + (-2867) * x^2 * y + (-4298) * x^2 * y^2 + (-10028) * x^2 * y^3 + (-14329) * x^2 * y^4 + (-1) * x^2 * y^5 + (5729) * x^3 * y + (8599) * x^3 * y^2 + (-20062) * x^3 * y^3 + (10031) * x^3 * y^4 + (-1) * x^4 + (5731) * x^4 * y + (4299) * x^4 * y^2 + (-10031) * x^4 * y^3 + (-2) * x^5 * y + (1) * x^5 * y^2 + (-1) * x^6 + (-1) * x^6 * y

theorem jacobian7_certificate0 (x y : R) :
    jacobian7_0A x y*smoothing 10031 x y 1+
      jacobian7_0B x y*smoothingDx 10031 x y 1+
      jacobian7_0C x y*smoothingDy 10031 x y 1=
      x-1+7*jacobian7_0Error x y := by
  unfold jacobian7_0A jacobian7_0B jacobian7_0C jacobian7_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian7_1A (x y : R) : R := (-1) + (1) * y^2 + (1) * x + (-2) * x * y + (-3) * x * y^2 + (-2) * x^2 + (3) * x^2 * y
def jacobian7_1B (x y : R) : R := (-1) + (2) * y + (2) * y^2 + (3) * x * y + (3) * x * y^2 + (-2) * x^2 + (-3) * x^2 * y + (-1) * x^2 * y^2 + (-3) * x^3 + (1) * x^3 * y
def jacobian7_1C (x y : R) : R := (1) + (-1) * y + (-2) * y^3 + (-3) * x + (-2) * x * y + (-3) * x * y^2 + (-1) * x * y^3 + (-1) * x^2 + (-1) * x^2 * y + (1) * x^2 * y^2
def jacobian7_1Error (x y : R) : R := (-1) * y^4 + (-1) * y^6 + (-2867) * x * y^2 + (5729) * x * y^3 + (5731) * x * y^4 + (-2) * x * y^5 + (-1) * x * y^6 + (2868) * x^2 * y + (-4298) * x^2 * y^2 + (8599) * x^2 * y^3 + (4299) * x^2 * y^4 + (1) * x^2 * y^5 + (-8595) * x^3 * y + (-10028) * x^3 * y^2 + (-20062) * x^3 * y^3 + (-10031) * x^3 * y^4 + (-2863) * x^4 * y + (-14329) * x^4 * y^2 + (10031) * x^4 * y^3 + (-1) * x^5 + (-2) * x^5 * y + (-1) * x^5 * y^2 + (-2) * x^6 + (1) * x^6 * y

theorem jacobian7_certificate1 (x y : R) :
    jacobian7_1A x y*smoothing 10031 x y 1+
      jacobian7_1B x y*smoothingDx 10031 x y 1+
      jacobian7_1C x y*smoothingDy 10031 x y 1=
      y-1+7*jacobian7_1Error x y := by
  unfold jacobian7_1A jacobian7_1B jacobian7_1C jacobian7_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical7 {K : Type*} [Field K] [CharP K 7]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    x=1 ∧ y=1 := by
  have hp : (7:K)=0 := CharP.cast_eq_zero K 7
  have h0 := jacobian7_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian7_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  exact ⟨sub_eq_zero.mp (by simpa using h0.symm),sub_eq_zero.mp (by simpa using h1.symm)⟩

def jacobian79_0A (x y : R) : R := (1) + (-8) * y + (14) * y^2 + (-8) * x + (-24) * x * y + (14) * x^2
def jacobian79_0B (x y : R) : R := (-8) + (22) * y + (25) * y^2 + (-20) * y^3 + (6) * x + (-10) * x * y + (3) * x * y^2 + (2) * x^2 + (6) * x^2 * y + (36) * x^3
def jacobian79_0C (x y : R) : R := (-8) + (1) * y + (-3) * y^2 + (36) * y^3 + (22) * x + (-20) * x * y + (-14) * x * y^2 + (25) * x^2 + (3) * x^2 * y
def jacobian79_0Error (x y : R) : R := (-1) * y^3 + (2) * y^6 + (-2032) * x * y^2 + (5587) * x * y^3 + (6347) * x * y^4 + (-5080) * x * y^5 + (-2032) * x^2 * y + (1906) * x^2 * y^2 + (-4316) * x^2 * y^3 + (11682) * x^2 * y^4 + (-1) * x^3 + (5587) * x^3 * y + (-5586) * x^3 * y^2 + (-5080) * x^3 * y^3 + (6347) * x^4 * y + (11682) * x^4 * y^2 + (2) * x^6

theorem jacobian79_certificate0 (x y : R) :
    jacobian79_0A x y*smoothing 10031 x y 1+
      jacobian79_0B x y*smoothingDx 10031 x y 1+
      jacobian79_0C x y*smoothingDy 10031 x y 1=
      1+79*jacobian79_0Error x y := by
  unfold jacobian79_0A jacobian79_0B jacobian79_0C jacobian79_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical79 {K : Type*} [Field K] [CharP K 79]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    False := by
  have hp : (79:K)=0 := CharP.cast_eq_zero K 79
  have h0 := jacobian79_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  simpa using h0

def jacobian127_0A (x y : R) : R := (1) + (33) * y + (14) * y^2 + (33) * x + (58) * x * y + (14) * x^2
def jacobian127_0B (x y : R) : R := (33) + (-19) * y + (24) * y^2 + (35) * y^3 + (-26) * x + (59) * x * y + (39) * x * y^2 + (-40) * x^2 + (49) * x^2 * y + (60) * x^3
def jacobian127_0C (x y : R) : R := (33) + (-49) * y + (-63) * y^2 + (60) * y^3 + (-19) * x + (13) * x * y + (-43) * x * y^2 + (24) * x^2 + (39) * x^2 * y
def jacobian127_0Error (x y : R) : R := (1) * y^3 + (-2) * y^4 + (-2) * y^5 + (2) * y^6 + (5214) * x * y^2 + (-3003) * x * y^3 + (3790) * x * y^4 + (5528) * x * y^5 + (5214) * x^2 * y + (-11770) * x^2 * y^2 + (1974) * x^2 * y^3 + (16746) * x^2 * y^4 + (1) * x^3 + (-3003) * x^3 * y + (-1660) * x^3 * y^2 + (5530) * x^3 * y^3 + (-1) * x^4 + (3792) * x^4 * y + (16746) * x^4 * y^2 + (-1) * x^5 + (2) * x^5 * y + (2) * x^6

theorem jacobian127_certificate0 (x y : R) :
    jacobian127_0A x y*smoothing 10031 x y 1+
      jacobian127_0B x y*smoothingDx 10031 x y 1+
      jacobian127_0C x y*smoothingDy 10031 x y 1=
      1+127*jacobian127_0Error x y := by
  unfold jacobian127_0A jacobian127_0B jacobian127_0C jacobian127_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical127 {K : Type*} [Field K] [CharP K 127]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    False := by
  have hp : (127:K)=0 := CharP.cast_eq_zero K 127
  have h0 := jacobian127_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  simpa using h0

def jacobian1297_0A (x y : R) : R := (-35) + (605) * y + (-517) * y^2 + (97) * y^3 + (477) * x + (387) * x * y + (422) * x * y^2 + (-222) * x^2
def jacobian1297_0B (x y : R) : R := (605) + (175) * y + (529) * y^2 + (-301) * y^3 + (464) * x + (614) * x * y + (-142) * x * y^2 + (300) * x * y^3 + (205) * x^2 + (-421) * x^2 * y + (543) * x^2 * y^2 + (-593) * x^3
def jacobian1297_0C (x y : R) : R := (476) + (390) * y + (422) * y^2 + (-195) * y^3 + (300) * y^4 + (599) * x + (429) * x * y + (110) * x * y^2 + (543) * x * y^3 + (524) * x^2 + (-416) * x^2 * y
def jacobian1297_0Error (x y : R) : R := (-1) * y^2 + (1) * y^3 + (1) * y^4 + (2) * y^5 + (-1) * y^6 + (1) * y^7 + (-2) * x * y + (9356) * x * y^2 + (2707) * x * y^3 + (8185) * x * y^4 + (-4656) * x * y^5 + (2) * x * y^6 + (-1) * x^2 + (7360) * x^2 * y + (12936) * x^2 * y^2 + (20705) * x^2 * y^3 + (-9215) * x^2 * y^4 + (10031) * x^2 * y^5 + (1) * x^3 + (9265) * x^3 * y + (13499) * x^3 * y^2 + (-1820) * x^3 * y^3 + (20062) * x^3 * y^4 + (1) * x^4 + (8109) * x^4 * y + (-17325) * x^4 * y^2 + (1) * x^4 * y^3 + (1) * x^5 + (-1) * x^5 * y + (2) * x^5 * y^2 + (-2) * x^6

theorem jacobian1297_certificate0 (x y : R) :
    jacobian1297_0A x y*smoothing 10031 x y 1+
      jacobian1297_0B x y*smoothingDx 10031 x y 1+
      jacobian1297_0C x y*smoothingDy 10031 x y 1=
      x-35+1297*jacobian1297_0Error x y := by
  unfold jacobian1297_0A jacobian1297_0B jacobian1297_0C jacobian1297_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian1297_1A (x y : R) : R := (-35) + (177) * y + (-522) * y^2 + (-475) * y^3 + (-249) * x + (-624) * x * y + (520) * x * y^2 + (-74) * x^2
def jacobian1297_1B (x y : R) : R := (176) + (599) * y + (524) * y^2 + (-301) * y^3 + (141) * x + (156) * x * y + (-266) * x * y^2 + (443) * x * y^3 + (-262) * x^2 + (156) * x^2 * y + (-130) * x^2 * y^2 + (-630) * x^3
def jacobian1297_1C (x y : R) : R := (-249) + (-584) * y + (529) * y^2 + (-518) * y^3 + (443) * y^4 + (175) * x + (-193) * x * y + (327) * x * y^2 + (-130) * x * y^3 + (529) * x^2 + (285) * x^2 * y
def jacobian1297_1Error (x y : R) : R := (-1) * y^2 + (-2) * y^3 + (-2) * y^4 + (2) * y^5 + (-2) * y^6 + (1) * y^7 + (2722) * x * y^2 + (9265) * x * y^3 + (8106) * x * y^4 + (-4656) * x * y^5 + (-3851) * x^2 * y + (-7123) * x^2 * y^2 + (11967) * x^2 * y^3 + (-16164) * x^2 * y^4 + (10031) * x^2 * y^5 + (2709) * x^3 * y + (-8962) * x^3 * y^2 + (2644) * x^3 * y^3 + (8184) * x^4 * y + (-5910) * x^4 * y^2 + (1) * x^4 * y^3 + (-1) * x^5 + (-2) * x^6

theorem jacobian1297_certificate1 (x y : R) :
    jacobian1297_1A x y*smoothing 10031 x y 1+
      jacobian1297_1B x y*smoothingDx 10031 x y 1+
      jacobian1297_1C x y*smoothingDy 10031 x y 1=
      y-35+1297*jacobian1297_1Error x y := by
  unfold jacobian1297_1A jacobian1297_1B jacobian1297_1C jacobian1297_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical1297 {K : Type*} [Field K] [CharP K 1297]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    x=35 ∧ y=35 := by
  have hp : (1297:K)=0 := CharP.cast_eq_zero K 1297
  have h0 := jacobian1297_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian1297_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  exact ⟨sub_eq_zero.mp (by simpa using h0.symm),sub_eq_zero.mp (by simpa using h1.symm)⟩

def jacobian1433_0A (x y : R) : R := (-1) + (-207) * y + (186) * y^2 + (322) * x + (188) * x * y + (-539) * x * y^2 + (428) * x^2 + (148) * x^2 * y
def jacobian1433_0B (x y : R) : R := (-207) + (393) * y + (-542) * y^2 + (-114) * y^3 + (483) * x + (-221) * x * y + (321) * x * y^2 + (636) * x^2 + (-47) * x^2 * y + (493) * x^2 * y^2 + (-107) * x^3 + (-37) * x^3 * y
def jacobian1433_0C (x y : R) : R := (321) + (-522) * y + (-335) * y^2 + (670) * y^3 + (107) * x + (-34) * x * y + (-47) * x * y^2 + (493) * x * y^3 + (498) * x^2 + (128) * x^2 * y + (-37) * x^2 * y^2
def jacobian1433_0Error (x y : R) : R := (1) * y^3 + (-1) * y^4 + (-1) * y^5 + (2) * y^6 + (-2898) * x * y^2 + (5503) * x * y^3 + (-7589) * x * y^4 + (-1596) * x * y^5 + (1) * x * y^6 + (4493) * x^2 * y + (-553) * x^2 * y^2 + (-9233) * x^2 * y^3 + (15176) * x^2 * y^4 + (-1) * x^3 + (1497) * x^3 * y + (10680) * x^3 * y^2 + (-1) * x^3 * y^3 + (10031) * x^3 * y^4 + (1) * x^4 + (6971) * x^4 * y + (3291) * x^4 * y^2 + (2) * x^5 + (1) * x^5 * y^2

theorem jacobian1433_certificate0 (x y : R) :
    jacobian1433_0A x y*smoothing 10031 x y 1+
      jacobian1433_0B x y*smoothingDx 10031 x y 1+
      jacobian1433_0C x y*smoothingDy 10031 x y 1=
      x-1+1433*jacobian1433_0Error x y := by
  unfold jacobian1433_0A jacobian1433_0B jacobian1433_0C jacobian1433_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian1433_1A (x y : R) : R := (-1) + (322) * y + (428) * y^2 + (-207) * x + (188) * x * y + (148) * x * y^2 + (186) * x^2 + (-539) * x^2 * y
def jacobian1433_1B (x y : R) : R := (321) + (107) * y + (498) * y^2 + (-114) * y^3 + (223) * x + (23) * x * y + (128) * x * y^2 + (410) * x^2 + (-47) * x^2 * y + (-37) * x^2 * y^2 + (670) * x^3 + (493) * x^3 * y
def jacobian1433_1C (x y : R) : R := (-207) + (-262) * y + (-109) * y^2 + (-107) * y^3 + (393) * x + (-278) * x * y + (-47) * x * y^2 + (-37) * x * y^3 + (-542) * x^2 + (321) * x^2 * y + (493) * x^2 * y^2
def jacobian1433_1Error (x y : R) : R := (-1) * y^3 + (-1) * y^4 + (4494) * x * y^2 + (1498) * x * y^3 + (6971) * x * y^4 + (-1596) * x * y^5 + (-2899) * x^2 * y + (-553) * x^2 * y^2 + (1048) * x^2 * y^3 + (3291) * x^2 * y^4 + (1) * x^2 * y^5 + (1) * x^3 + (5502) * x^3 * y + (399) * x^3 * y^2 + (-1) * x^3 * y^3 + (1) * x^4 + (-7589) * x^4 * y + (15176) * x^4 * y^2 + (10031) * x^4 * y^3 + (1) * x^5 + (2) * x^6 + (1) * x^6 * y

theorem jacobian1433_certificate1 (x y : R) :
    jacobian1433_1A x y*smoothing 10031 x y 1+
      jacobian1433_1B x y*smoothingDx 10031 x y 1+
      jacobian1433_1C x y*smoothingDy 10031 x y 1=
      y-1+1433*jacobian1433_1Error x y := by
  unfold jacobian1433_1A jacobian1433_1B jacobian1433_1C jacobian1433_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical1433 {K : Type*} [Field K] [CharP K 1433]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    x=1 ∧ y=1 := by
  have hp : (1433:K)=0 := CharP.cast_eq_zero K 1433
  have h0 := jacobian1433_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian1433_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  exact ⟨sub_eq_zero.mp (by simpa using h0.symm),sub_eq_zero.mp (by simpa using h1.symm)⟩

def jacobian2029_0A (x y : R) : R := (-803) + (234) * y + (-362) * y^2 + (-689) * y^3 + (687) * x + (-593) * x * y + (-806) * x^2
def jacobian2029_0B (x y : R) : R := (233) + (-595) * y + (621) * y^2 + (1011) * y^3 + (-715) * x + (185) * x * y + (87) * x * y^2 + (-335) * x * y^3 + (-679) * x^2 + (-359) * x^2 * y + (-813) * x^3
def jacobian2029_0C (x y : R) : R := (686) + (-913) * y + (-313) * y^2 + (-924) * y^3 + (-335) * y^4 + (537) * x + (-140) * x * y + (-982) * x * y^2 + (395) * x^2 + (593) * x^2 * y
def jacobian2029_0Error (x y : R) : R := (1) + (1) * y^3 + (-3) * y^4 + (-1) * y^5 + (-2) * y^6 + (-1) * y^7 + (2306) * x * y^2 + (-5882) * x * y^3 + (6141) * x * y^4 + (9995) * x * y^5 + (-1) * x^2 + (6784) * x^2 * y + (-20066) * x^2 * y^2 + (-106) * x^2 * y^3 + (-10064) * x^2 * y^4 + (-10031) * x^2 * y^5 + (5309) * x^3 * y + (-4699) * x^3 * y^2 + (-16189) * x^3 * y^3 + (-2) * x^4 + (3907) * x^4 * y + (-6160) * x^4 * y^2 + (-1) * x^4 * y^3 + (-1) * x^5 + (-1) * x^5 * y + (-2) * x^6

theorem jacobian2029_certificate0 (x y : R) :
    jacobian2029_0A x y*smoothing 10031 x y 1+
      jacobian2029_0B x y*smoothingDx 10031 x y 1+
      jacobian2029_0C x y*smoothingDy 10031 x y 1=
      x+y-1587-1245+2029*jacobian2029_0Error x y := by
  unfold jacobian2029_0A jacobian2029_0B jacobian2029_0C jacobian2029_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian2029_1A (x y : R) : R := (-431) + (-297) * y + (-169) * y^2 + (326) * y^3 + (246) * x + (-109) * x * y + (592) * x^2
def jacobian2029_1B (x y : R) : R := (-297) + (128) * y + (336) * y^2 + (891) * y^3 + (-582) * x + (687) * x * y + (426) * x * y^2 + (933) * x * y^3 + (953) * x^2 + (-480) * x^2 * y + (-148) * x^3
def jacobian2029_1C (x y : R) : R := (-980) + (-600) * y + (297) * y^2 + (-465) * y^3 + (933) * y^4 + (-458) * x + (133) * x * y + (-144) * x * y^2 + (-730) * x^2 + (188) * x^2 * y
def jacobian2029_1Error (x y : R) : R := (-974) + (-2) * y^3 + (-2) * y^4 + (-1) * y^6 + (2) * y^7 + (2) * x + (2) * x * y + (-2936) * x * y^2 + (1264) * x * y^3 + (3321) * x * y^4 + (8808) * x * y^5 + (1) * x^2 + (-9689) * x^2 * y + (-13819) * x^2 * y^2 + (8260) * x^2 * y^3 + (-1222) * x^2 * y^4 + (20062) * x^2 * y^5 + (-4529) * x^3 * y + (11955) * x^3 * y^2 + (-6707) * x^3 * y^3 + (-1) * x^4 + (-7217) * x^4 * y + (3323) * x^4 * y^2 + (2) * x^4 * y^3 + (2) * x^5 + (-1) * x^5 * y

theorem jacobian2029_certificate1 (x y : R) :
    jacobian2029_1A x y*smoothing 10031 x y 1+
      jacobian2029_1B x y*smoothingDx 10031 x y 1+
      jacobian2029_1C x y*smoothingDy 10031 x y 1=
      (x-1587)*(x-1245)+2029*jacobian2029_1Error x y := by
  unfold jacobian2029_1A jacobian2029_1B jacobian2029_1C jacobian2029_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical2029 {K : Type*} [Field K] [CharP K 2029]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    (x=1587 ∧ y=1245) ∨ (x=1245 ∧ y=1587) := by
  have hp : (2029:K)=0 := CharP.cast_eq_zero K 2029
  have h0 := jacobian2029_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian2029_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  have hprod : (x-1587)*(x-1245)=0 := by simpa using h1.symm
  rcases mul_eq_zero.mp hprod with ha | hb
  · have hxa : x=1587 := sub_eq_zero.mp ha
    left
    refine ⟨hxa,?_⟩
    linear_combination -h0-hxa
  · have hxb : x=1245 := sub_eq_zero.mp hb
    right
    refine ⟨hxb,?_⟩
    linear_combination -h0-hxb

def jacobian1241957_0A (x y : R) : R := (-600910) + (220677) * y + (-480529) * y^2 + (196271) * y^3 + (470135) * x + (149845) * x * y + (-194292) * x * y^2 + (-492887) * x^2
def jacobian1241957_0B (x y : R) : R := (220677) + (540751) * y + (294099) * y^2 + (344669) * y^3 + (-319808) * x + (-339364) * x * y + (65333) * x * y^2 + (-359557) * x * y^3 + (-428023) * x^2 + (273028) * x^2 * y + (48573) * x^2 * y^2 + (433711) * x^3
def jacobian1241957_0C (x y : R) : R := (470134) + (-311059) * y + (30998) * y^2 + (-190357) * y^3 + (-359557) * y^4 + (278936) * x + (116494) * x * y + (-451776) * x * y^2 + (48573) * x * y^3 + (603772) * x^2 + (-202114) * x^2 * y
def jacobian1241957_0Error (x y : R) : R := (-1) * y^2 + (1) * y^3 + (-2) * y^4 + (-1) * y^6 + (-1) * y^7 + (3565) * x * y^2 + (8736) * x * y^3 + (4752) * x * y^4 + (5567) * x * y^5 + (-1) * x^2 + (7595) * x^2 * y + (-15044) * x^2 * y^2 + (-3196) * x^2 * y^3 + (-5901) * x^2 * y^4 + (-10031) * x^2 * y^5 + (4507) * x^3 * y + (-1234) * x^3 * y^2 + (-1676) * x^3 * y^3 + (-2) * x^4 + (9752) * x^4 * y + (-240) * x^4 * y^2 + (-1) * x^4 * y^3 + (-1) * x^5 + (1) * x^5 * y + (1) * x^6

theorem jacobian1241957_certificate0 (x y : R) :
    jacobian1241957_0A x y*smoothing 10031 x y 1+
      jacobian1241957_0B x y*smoothingDx 10031 x y 1+
      jacobian1241957_0C x y*smoothingDy 10031 x y 1=
      x-600910+1241957*jacobian1241957_0Error x y := by
  unfold jacobian1241957_0A jacobian1241957_0B jacobian1241957_0C jacobian1241957_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian1241957_1A (x y : R) : R := (-600910) + (-412265) * y + (-133330) * y^2 + (-353568) * y^3 + (309069) * x + (-196214) * x * y + (-146278) * x * y^2 + (-392137) * x^2
def jacobian1241957_1B (x y : R) : R := (-412266) + (278936) * y + (603772) * y^2 + (344669) * y^3 + (-86737) * x + (-15019) * x * y + (239086) * x * y^2 + (88392) * x * y^3 + (233222) * x^2 + (-571925) * x^2 * y + (-584409) * x^2 * y^2 + (-212455) * x^3
def jacobian1241957_1C (x y : R) : R := (309069) + (-544130) * y + (-431745) * y^2 + (-587646) * y^3 + (88392) * y^4 + (540751) * x + (387655) * x * y + (143730) * x * y^2 + (-584409) * x * y^3 + (294099) * x^2 + (21137) * x^2 * y
def jacobian1241957_1Error (x y : R) : R := (-3) * y^4 + (-2) * y^5 + (-2) * y^6 + (1) * x * y + (-6658) * x * y^2 + (4508) * x * y^3 + (9755) * x * y^4 + (5568) * x * y^5 + (-2) * x * y^6 + (-1) * x^2 + (4992) * x^2 * y + (-15044) * x^2 * y^2 + (-10544) * x^2 * y^3 + (-6706) * x^2 * y^4 + (-2) * x^3 + (8735) * x^3 * y + (12529) * x^3 * y^2 + (-8499) * x^3 * y^3 + (-20062) * x^3 * y^4 + (-1) * x^4 + (4751) * x^4 * y + (-6257) * x^4 * y^2 + (1) * x^5 + (-2) * x^5 * y + (-2) * x^5 * y^2 + (-1) * x^6

theorem jacobian1241957_certificate1 (x y : R) :
    jacobian1241957_1A x y*smoothing 10031 x y 1+
      jacobian1241957_1B x y*smoothingDx 10031 x y 1+
      jacobian1241957_1C x y*smoothingDy 10031 x y 1=
      y-600910+1241957*jacobian1241957_1Error x y := by
  unfold jacobian1241957_1A jacobian1241957_1B jacobian1241957_1C jacobian1241957_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical1241957 {K : Type*} [Field K] [CharP K 1241957]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    x=600910 ∧ y=600910 := by
  have hp : (1241957:K)=0 := CharP.cast_eq_zero K 1241957
  have h0 := jacobian1241957_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian1241957_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  exact ⟨sub_eq_zero.mp (by simpa using h0.symm),sub_eq_zero.mp (by simpa using h1.symm)⟩

def jacobian77878579_0A (x y : R) : R := (27442703) + (-27264364) * y + (-31947954) * y^2 + (35350541) * y^3 + (-6604761) * x + (-29441679) * x * y + (-14490463) * x^2
def jacobian77878579_0B (x y : R) : R := (-27264365) + (-4683589) * y + (13615082) * y^2 + (30100413) * y^3 + (6785674) * x + (1904196) * x * y + (-851888) * x * y^2 + (-28307280) * x * y^3 + (21120835) * x^2 + (-12109225) * x^2 * y + (-15847029) * x^3
def jacobian77878579_0C (x y : R) : R := (-6604762) + (4068198) * y + (33810839) * y^2 + (-30952301) * y^3 + (-28307280) * y^4 + (-7885701) * x + (779293) * x * y + (-6028415) * x * y^2 + (-23293180) * x^2 + (-9766219) * x^2 * y
def jacobian77878579_0Error (x y : R) : R := (2) + (1) * y^5 + (-2) * y^6 + (-1) * y^7 + (-7024) * x * y^2 + (-1207) * x * y^3 + (3508) * x * y^4 + (7754) * x * y^5 + (-1702) * x^2 * y + (6331) * x^2 * y^2 + (5689) * x^2 * y^3 + (-12308) * x^2 * y^4 + (-10031) * x^2 * y^5 + (-1) * x^3 + (-2031) * x^3 * y + (4793) * x^3 * y^2 + (-8463) * x^3 * y^3 + (1) * x^4 + (-6000) * x^4 * y + (-8465) * x^4 * y^2 + (-1) * x^4 * y^3 + (1) * x^5 + (-1) * x^5 * y + (-1) * x^6

theorem jacobian77878579_certificate0 (x y : R) :
    jacobian77878579_0A x y*smoothing 10031 x y 1+
      jacobian77878579_0B x y*smoothingDx 10031 x y 1+
      jacobian77878579_0C x y*smoothingDy 10031 x y 1=
      x+y-76427772-51886683+77878579*jacobian77878579_0Error x y := by
  unfold jacobian77878579_0A jacobian77878579_0B jacobian77878579_0C jacobian77878579_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian77878579_1A (x y : R) : R := (27315377) + (16776181) * y + (25429412) * y^2 + (25256605) * y^3 + (-4181887) * x + (21267341) * x * y + (3119512) * x^2
def jacobian77878579_1B (x y : R) : R := (16776181) + (8653231) * y + (-32016407) * y^2 + (-6875492) * y^3 + (-37677978) * x + (7290943) * x * y + (-13232845) * x * y^2 + (-25783796) * x * y^3 + (-18424173) * x^2 + (-24786480) * x^2 * y + (-779878) * x^3
def jacobian77878579_1C (x y : R) : R := (-31624590) + (-16551819) * y + (-25382563) * y^2 + (-6357353) * y^3 + (-25783796) * y^4 + (34744101) * x + (-35909790) * x * y + (-34520902) * x * y^2 + (32360623) * x^2 + (-10514300) * x^2 * y
def jacobian77878579_1Error (x y : R) : R := (-50920081) + (-1) * y^3 + (-1) * y^5 + (-1) * y^7 + (2) * x + (1) * x * y + (4322) * x * y^2 + (2232) * x * y^3 + (-8249) * x * y^4 + (-1772) * x * y^5 + (-8146) * x^2 * y + (-10450) * x^2 * y^2 + (-2497) * x^2 * y^3 + (-1771) * x^2 * y^4 + (-10031) * x^2 * y^5 + (8951) * x^3 * y + (-14536) * x^3 * y^2 + (-12539) * x^3 * y^3 + (-2) * x^4 + (8337) * x^4 * y + (-2508) * x^4 * y^2 + (-1) * x^4 * y^3 + (-1) * x^5 + (-1) * x^5 * y

theorem jacobian77878579_certificate1 (x y : R) :
    jacobian77878579_1A x y*smoothing 10031 x y 1+
      jacobian77878579_1B x y*smoothingDx 10031 x y 1+
      jacobian77878579_1C x y*smoothingDy 10031 x y 1=
      (x-76427772)*(x-51886683)+77878579*jacobian77878579_1Error x y := by
  unfold jacobian77878579_1A jacobian77878579_1B jacobian77878579_1C jacobian77878579_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical77878579 {K : Type*} [Field K] [CharP K 77878579]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    (x=76427772 ∧ y=51886683) ∨ (x=51886683 ∧ y=76427772) := by
  have hp : (77878579:K)=0 := CharP.cast_eq_zero K 77878579
  have h0 := jacobian77878579_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian77878579_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  have hprod : (x-76427772)*(x-51886683)=0 := by simpa using h1.symm
  rcases mul_eq_zero.mp hprod with ha | hb
  · have hxa : x=76427772 := sub_eq_zero.mp ha
    left
    refine ⟨hxa,?_⟩
    linear_combination -h0-hxa
  · have hxb : x=51886683 := sub_eq_zero.mp hb
    right
    refine ⟨hxb,?_⟩
    linear_combination -h0-hxb

def jacobian131159911_0A (x y : R) : R := (2096754) + (22135072) * y + (54605325) * y^2 + (-10142983) * y^3 + (-42470152) * x + (36223529) * x * y + (-46437687) * x^2
def jacobian131159911_0B (x y : R) : R := (22135071) + (32470254) * y + (49825973) * y^2 + (29887562) * y^3 + (22602766) * x + (-55025946) * x * y + (-16553747) * x * y^2 + (-30254232) * x * y^3 + (10617538) * x^2 + (-41845860) * x^2 * y + (-21180556) * x^3
def jacobian131159911_0C (x y : R) : R := (-42470153) + (52194173) * y + (-63641833) * y^2 + (-46441309) * y^3 + (-30254232) * y^4 + (-3967534) * x + (50023504) * x * y + (-19571240) * x * y^2 + (-38652093) * x^2 + (1094064) * x^2 * y
def jacobian131159911_0Error (x y : R) : R := (1) + (-2) * y^3 + (1) * y^4 + (-2) * y^5 + (-1) * y^6 + (-1) * y^7 + (3385) * x * y^2 + (4967) * x * y^3 + (7623) * x * y^4 + (4572) * x * y^5 + (-6497) * x^2 * y + (11602) * x^2 * y^2 + (-16459) * x^2 * y^3 + (-5459) * x^2 * y^4 + (-10031) * x^2 * y^5 + (1) * x^3 + (-605) * x^3 * y + (6030) * x^3 * y^2 + (-6623) * x^3 * y^3 + (1) * x^4 + (-5913) * x^4 * y + (-6624) * x^4 * y^2 + (-1) * x^4 * y^3 + (-1) * x^5 * y + (-1) * x^6

theorem jacobian131159911_certificate0 (x y : R) :
    jacobian131159911_0A x y*smoothing 10031 x y 1+
      jacobian131159911_0B x y*smoothingDx 10031 x y 1+
      jacobian131159911_0C x y*smoothingDy 10031 x y 1=
      x+y-88848881-40214276+131159911*jacobian131159911_0Error x y := by
  unfold jacobian131159911_0A jacobian131159911_0B jacobian131159911_0C jacobian131159911_0Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

def jacobian131159911_1A (x y : R) : R := (51519101) + (-8812391) * y + (41812940) * y^2 + (-60197011) * y^3 + (-14425047) * x + (-41952927) * x * y + (-8693077) * x^2
def jacobian131159911_1B (x y : R) : R := (-8812391) + (50625331) * y + (-45749635) * y^2 + (20651548) * y^3 + (-23649347) * x + (-47203652) * x * y + (10198313) * x * y^2 + (-17740725) * x * y^3 + (-29183716) * x^2 + (-22301746) * x^2 * y + (34963247) * x^3
def jacobian131159911_1C (x y : R) : R := (-16521801) + (-19154297) * y + (-25423993) * y^2 + (-10453235) * y^3 + (-17740725) * y^4 + (7828723) * x + (23608642) * x * y + (53414109) * x * y^2 + (-43078287) * x^2 + (-20480809) * x^2 * y
def jacobian131159911_1Error (x y : R) : R := (-27241505) + (-1) * y^3 + (-1) * y^5 + (-1) * y^7 + (1) * x + (-1348) * x * y^2 + (7745) * x * y^3 + (-6997) * x * y^4 + (3161) * x * y^5 + (-2527) * x^2 * y + (-2606) * x^2 * y^2 + (-11785) * x^2 * y^3 + (3159) * x^2 * y^4 + (-10031) * x^2 * y^5 + (1200) * x^3 * y + (-1957) * x^3 * y^2 + (1551) * x^3 * y^3 + (-6591) * x^4 * y + (1551) * x^4 * y^2 + (-1) * x^4 * y^3 + (-1) * x^5 + (-1) * x^5 * y + (1) * x^6

theorem jacobian131159911_certificate1 (x y : R) :
    jacobian131159911_1A x y*smoothing 10031 x y 1+
      jacobian131159911_1B x y*smoothingDx 10031 x y 1+
      jacobian131159911_1C x y*smoothingDy 10031 x y 1=
      (x-88848881)*(x-40214276)+131159911*jacobian131159911_1Error x y := by
  unfold jacobian131159911_1A jacobian131159911_1B jacobian131159911_1C jacobian131159911_1Error
    smoothing smoothingDx smoothingDy node nodeDx nodeDy
  ring

theorem affine_critical131159911 {K : Type*} [Field K] [CharP K 131159911]
    {x y : K} (hf : smoothing 10031 x y 1=0)
    (hx : smoothingDx 10031 x y 1=0) (hy : smoothingDy 10031 x y 1=0) :
    (x=88848881 ∧ y=40214276) ∨ (x=40214276 ∧ y=88848881) := by
  have hp : (131159911:K)=0 := CharP.cast_eq_zero K 131159911
  have h0 := jacobian131159911_certificate0 x y
  rw [hf,hx,hy,hp] at h0
  have h1 := jacobian131159911_certificate1 x y
  rw [hf,hx,hy,hp] at h1
  have hprod : (x-88848881)*(x-40214276)=0 := by simpa using h1.symm
  rcases mul_eq_zero.mp hprod with ha | hb
  · have hxa : x=88848881 := sub_eq_zero.mp ha
    left
    refine ⟨hxa,?_⟩
    linear_combination -h0-hxa
  · have hxb : x=40214276 := sub_eq_zero.mp hb
    right
    refine ⟨hxb,?_⟩
    linear_combination -h0-hxb

end ArithCoh.Parshin.IterationSixteen
