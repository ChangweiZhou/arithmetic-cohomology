import RequestProject.Parshin.IterationFifteen.PatchMass

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.IterationFifteen
open IterationThirteen

/-- Bound the actual scaled derivative on the proposed outer regions.
No branch selection or nonvanishing is smuggled into this norm estimate. -/
theorem outer_gradient_bound {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {x z : ℂ} (hx : ‖x‖≤101/100) (hz : ‖z‖≤38/25) :
    ‖(e:ℂ)*smoothingDy ((e:ℂ)⁻¹^2) x ((e:ℂ)*z) 1‖<4 := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hxc : ‖x+1‖≤201/100 := by
    have h := norm_add_le x (1:ℂ)
    norm_num at h
    linarith
  rw [outer_scaled_actual_gradient _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))]
  calc
    _ ≤ ‖2*x^2*z-(e:ℂ)*x*(x+1)-2*(e:ℂ)^2*x*z‖+‖4*(e:ℂ)^4*z^3‖ := norm_add_le _ _
    _ ≤ (‖2*x^2*z-(e:ℂ)*x*(x+1)‖+‖2*(e:ℂ)^2*x*z‖)+‖4*(e:ℂ)^4*z^3‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ ((‖2*x^2*z‖+‖(e:ℂ)*x*(x+1)‖)+‖2*(e:ℂ)^2*x*z‖)+‖4*(e:ℂ)^4*z^3‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ 2*(101/100:ℝ)^2*(38/25)+(1/100)*(101/100)*(201/100)+
        2*(1/100)^2*(101/100)*(38/25)+4*(1/100)^4*(38/25)^3 := by
      simp only [norm_mul,norm_pow,Complex.norm_ofNat,hn]
      gcongr
    _ < 4 := by norm_num

theorem inner_gradient_bound {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {u z : ℂ} (hu : ‖u‖≤1/100) (hz : ‖z‖≤11/10) :
    ‖smoothingDy ((e:ℂ)⁻¹^2) ((e:ℂ)*u) z 1‖<6 := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hs : ‖(e:ℂ)*u+2*z+1‖≤32001/10000 := by
    calc
      _ ≤ ‖(e:ℂ)*u+2*z‖+‖(1:ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(e:ℂ)*u‖+‖2*z‖+‖(1:ℂ)‖ := by gcongr;exact norm_add_le _ _
      _ ≤ (1/100:ℝ)*(1/100)+2*(11/10)+1 := by
        simp only [norm_mul,Complex.norm_ofNat,norm_one,hn]
        gcongr
      _ = _ := by norm_num
  rw [inner_actual_gradient _ _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt he))]
  calc
    _ ≤ ‖4*z^3-(e:ℂ)*u*((e:ℂ)*u+2*z+1)‖+‖2*u^2*z‖ := norm_add_le _ _
    _ ≤ (‖4*z^3‖+‖(e:ℂ)*u*((e:ℂ)*u+2*z+1)‖)+‖2*u^2*z‖ := by
      gcongr;exact norm_sub_le _ _
    _ ≤ 4*(11/10:ℝ)^3+(1/100)*(1/100)*(32001/10000)+2*(1/100)^2*(11/10) := by
      simp only [norm_mul,norm_pow,Complex.norm_ofNat,hn]
      gcongr
    _ < 6 := by norm_num


def pencilNumerator (e : ℝ) (up um u0 zp zm v : ℂ) : ℂ :=
  (-2+um-up)*v+(e:ℂ)*zm*(1+up-(e:ℂ)*u0)+(e:ℂ)*zp*((e:ℂ)*u0+1-um)

theorem pencil_numerator_lower {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {up um u0 zp zm v : ℂ}
    (hup : ‖up‖≤1/100) (hum : ‖um‖≤1/100) (hu0 : ‖u0‖≤1/100)
    (hzp : ‖zp‖≤38/25) (hzm : ‖zm‖≤38/25) (hv : 9/10≤‖v‖) :
    1<‖pencilNumerator e up um u0 zp zm v‖ := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hdiff : ‖um-up‖≤1/50 := (norm_sub_le _ _).trans (by linarith)
  have hi := norm_le_insert (-2+um-up) (-2:ℂ)
  have hed : (-2+um-up)-(-2)=um-up := by ring
  rw [hed] at hi
  norm_num only [norm_neg,Complex.norm_ofNat] at hi
  have hlarge : 99/50≤‖(-2:ℂ)+um-up‖ := by linarith
  have ha : ‖1+up-(e:ℂ)*u0‖≤10101/10000 := by
    calc
      _ ≤ ‖1+up‖+‖(e:ℂ)*u0‖ := norm_sub_le _ _
      _ ≤ ‖(1:ℂ)‖+‖up‖+‖(e:ℂ)*u0‖ := by gcongr;exact norm_add_le _ _
      _ ≤ 1+(1/100:ℝ)+(1/100)*(1/100) := by
        simp only [norm_one,norm_mul,hn]
        gcongr
      _ = _ := by norm_num
  have hb : ‖(e:ℂ)*u0+1-um‖≤10101/10000 := by
    calc
      _ ≤ ‖(e:ℂ)*u0+1‖+‖um‖ := norm_sub_le _ _
      _ ≤ ‖(e:ℂ)*u0‖+‖(1:ℂ)‖+‖um‖ := by gcongr;exact norm_add_le _ _
      _ ≤ (1/100:ℝ)*(1/100)+1+(1/100) := by
        simp only [norm_one,norm_mul,hn]
        gcongr
      _ = _ := by norm_num
  have herr : ‖(e:ℂ)*zm*(1+up-(e:ℂ)*u0)+(e:ℂ)*zp*((e:ℂ)*u0+1-um)‖≤
      2*(1/100:ℝ)*(38/25)*(10101/10000) := by
    calc
      _ ≤ ‖(e:ℂ)*zm*(1+up-(e:ℂ)*u0)‖+‖(e:ℂ)*zp*((e:ℂ)*u0+1-um)‖ := norm_add_le _ _
      _ ≤ (1/100:ℝ)*(38/25)*(10101/10000)+(1/100:ℝ)*(38/25)*(10101/10000) := by
        simp only [norm_mul,hn]
        gcongr
      _ = _ := by ring
  have hl : (99/50:ℝ)*(9/10)≤‖(-2+um-up)*v‖ := by
    rw [norm_mul]
    gcongr
  have hin := norm_le_insert (pencilNumerator e up um u0 zp zm v) ((-2+um-up)*v)
  have hen : pencilNumerator e up um u0 zp zm v-(-2+um-up)*v=
      (e:ℂ)*zm*(1+up-(e:ℂ)*u0)+(e:ℂ)*zp*((e:ℂ)*u0+1-um) := by
    unfold pencilNumerator
    ring
  rw [hen] at hin
  linarith

theorem pencil_evaluation_det (t : ℝ) (xp xm x0 yp ym y0 : ℂ)
    (hp : smoothingDy (t:ℂ) xp yp 1≠0)
    (hm : smoothingDy (t:ℂ) xm ym 1≠0)
    (h0 : smoothingDy (t:ℂ) x0 y0 1≠0) :
    (HodgePatch.evaluationMatrix (pencilResidues t) ![(xp,yp),(xm,ym),(x0,y0)]).det=
      ((xm-xp)*y0+ym*(xp-x0)+yp*(x0-xm))/
      (smoothingDy (t:ℂ) xp yp 1*smoothingDy (t:ℂ) xm ym 1*smoothingDy (t:ℂ) x0 y0 1) := by
  simp [Matrix.det_fin_three,HodgePatch.evaluationMatrix,pencilResidues]
  field_simp [hp,hm,h0]
  ring


def pencilPatchPoints (e : ℝ) (up um u0 zp zm v : ℂ) : Fin 3 → ℂ × ℂ :=
  ![(1+up,(e:ℂ)*zp),(-1+um,(e:ℂ)*zm),((e:ℂ)*u0,v)]

/-- A pointwise bound for the actual canonical residue coefficients on the
proposed patches. Existence of the holomorphic branches remains separate. -/
theorem pencil_residue_determinant_lower {e : ℝ} (he : 0<e) (heb : e≤1/100)
    {up um u0 zp zm v : ℂ}
    (hup : ‖up‖≤1/100) (hum : ‖um‖≤1/100) (hu0 : ‖u0‖≤1/100)
    (hzp : ‖zp‖≤38/25) (hzm : ‖zm‖≤38/25)
    (hvlo : 9/10≤‖v‖) (hvhi : ‖v‖≤11/10)
    (hp : smoothingDy ((e⁻¹^2:ℝ):ℂ) (1+up) ((e:ℂ)*zp) 1≠0)
    (hm : smoothingDy ((e⁻¹^2:ℝ):ℂ) (-1+um) ((e:ℂ)*zm) 1≠0)
    (h0 : smoothingDy ((e⁻¹^2:ℝ):ℂ) ((e:ℂ)*u0) v 1≠0) :
    e^2/96<‖(HodgePatch.evaluationMatrix (pencilResidues (e⁻¹^2))
      (pencilPatchPoints e up um u0 zp zm v)).det‖ := by
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  have hxp : ‖(1:ℂ)+up‖≤101/100 := by
    have h := norm_add_le (1:ℂ) up
    norm_num at h
    linarith
  have hxm : ‖(-1:ℂ)+um‖≤101/100 := by
    have h := norm_add_le (-1:ℂ) um
    norm_num at h
    linarith
  have hbplus := outer_gradient_bound he heb hxp hzp
  have hbminus := outer_gradient_bound he heb hxm hzm
  have hbzero := inner_gradient_bound he heb hu0 hvhi
  simp only [← Complex.ofReal_inv,← Complex.ofReal_pow,norm_mul,hn] at hbplus hbminus hbzero
  let fp := smoothingDy ((e⁻¹^2:ℝ):ℂ) (1+up) ((e:ℂ)*zp) 1
  let fm := smoothingDy ((e⁻¹^2:ℝ):ℂ) (-1+um) ((e:ℂ)*zm) 1
  let f0 := smoothingDy ((e⁻¹^2:ℝ):ℂ) ((e:ℂ)*u0) v 1
  have hprod : e^2*‖fp*fm*f0‖≤96 := by
    calc
      _ = (e*‖fp‖)*(e*‖fm‖)*‖f0‖ := by rw [norm_mul,norm_mul];ring
      _ ≤ 4*4*(6:ℝ) := by
        gcongr
      _ = _ := by norm_num
  have hden : 0<‖fp*fm*f0‖ := norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hp hm) h0)
  rw [pencilPatchPoints,pencil_evaluation_det _ _ _ _ _ _ _ hp hm h0]
  have hnum :
      ((-1+um)-(1+up))*v+((e:ℂ)*zm)*((1+up)-(e:ℂ)*u0)+
        ((e:ℂ)*zp)*((e:ℂ)*u0-(-1+um))=pencilNumerator e up um u0 zp zm v := by
    unfold pencilNumerator
    ring
  rw [hnum,norm_div]
  change e^2/96<‖pencilNumerator e up um u0 zp zm v‖/‖fp*fm*f0‖
  apply (lt_div_iff₀ hden).mpr
  have hl := pencil_numerator_lower he heb hup hum hu0 hzp hzm hvlo
  nlinarith only [hl,hprod]

end ArithCoh.Parshin.IterationFifteen
