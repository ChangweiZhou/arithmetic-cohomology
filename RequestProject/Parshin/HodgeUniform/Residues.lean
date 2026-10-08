import RequestProject.Parshin.HodgeUniform.Derivatives
import RequestProject.Parshin.HodgePatch.GramIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.Data.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.HodgeUniform
open HodgePatch MeasureTheory
open scoped BigOperators

def points (t : ℝ) (up um u0 zp zm v : ℂ) : Fin 3 → ℂ × ℂ :=
  ![(Complex.I+up*(t:ℂ)^2,zp*(t:ℂ)^4),
    (-Complex.I+um*(t:ℂ)^2,zm*(t:ℂ)^4),(u0*(t:ℂ)^2,(t:ℂ)*v)]

def residues (k : ℝ) (i : Fin 3) (p : ℂ × ℂ) : ℂ := ![p.1,p.2,1] i / fy k p.1 p.2

def scaledNumerator (t : ℝ) (up um u0 zp zm v : ℂ) : ℂ :=
  (2*Complex.I+(up-um)*(t:ℂ)^2)*v+
    (t:ℂ)^3*zp*(-Complex.I+(um-u0)*(t:ℂ)^2)+
    (t:ℂ)^3*zm*(-Complex.I+(u0-up)*(t:ℂ)^2)

theorem numerator_lower {t : ℝ} {up um u0 zp zm v : ℂ}
    (ht : 0 ≤ t) (hb : t ≤ 1/20)
    (hup : ‖up‖ ≤ 1/10) (hum : ‖um‖ ≤ 1/10) (hu0 : ‖u0‖ ≤ 1/10)
    (hzp : ‖zp‖ ≤ 1/20) (hzm : ‖zm‖ ≤ 1/20) (hv : ‖v-1‖ ≤ 1/5) :
    3/2 < ‖scaledNumerator t up um u0 zp zm v‖ := by
  obtain ⟨hn,h2,h3,_,_,_⟩ := small_powers ht hb
  have hvn : ‖v‖ ≤ 6/5 := by
    have h := norm_le_insert 1 v
    rw [norm_sub_rev] at h
    norm_num at h; linarith
  have hdiff (a b : ℂ) (ha : ‖a‖ ≤ 1/10) (hb : ‖b‖ ≤ 1/10) :
      ‖(a-b)*(t:ℂ)^2‖ ≤ 1/2000 := by
    rw [norm_mul,norm_pow,hn]
    have hab : ‖a-b‖ ≤ 1/5 := (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ (1/5:ℝ)*(1/20)^2 := by gcongr
         _ = _ := by norm_num
  have hd := hdiff up um hup hum
  have hm := (norm_add_le (-Complex.I) ((um-u0)*(t:ℂ)^2)).trans
    (add_le_add le_rfl (hdiff um u0 hum hu0))
  have hp := (norm_add_le (-Complex.I) ((u0-up)*(t:ℂ)^2)).trans
    (add_le_add le_rfl (hdiff u0 up hu0 hup))
  norm_num only [norm_neg,Complex.norm_I] at hm hp
  have he : scaledNumerator t up um u0 zp zm v-2*Complex.I =
      (up-um)*(t:ℂ)^2*v+2*Complex.I*(v-1)+
      (t:ℂ)^3*zp*(-Complex.I+(um-u0)*(t:ℂ)^2)+
      (t:ℂ)^3*zm*(-Complex.I+(u0-up)*(t:ℂ)^2) := by unfold scaledNumerator; ring
  have herr : ‖scaledNumerator t up um u0 zp zm v-2*Complex.I‖ ≤
      (1/2000:ℝ)*(6/5)+2*(1/5)+2*(1/20)^3*(1/20)*(2001/2000) := by
    rw [he]
    calc
      _ ≤ ‖(up-um)*(t:ℂ)^2*v+2*Complex.I*(v-1)+(t:ℂ)^3*zp*(-Complex.I+(um-u0)*(t:ℂ)^2)‖+
        ‖(t:ℂ)^3*zm*(-Complex.I+(u0-up)*(t:ℂ)^2)‖ := norm_add_le _ _
      _ ≤ (‖(up-um)*(t:ℂ)^2*v+2*Complex.I*(v-1)‖+‖(t:ℂ)^3*zp*(-Complex.I+(um-u0)*(t:ℂ)^2)‖)+
        ‖(t:ℂ)^3*zm*(-Complex.I+(u0-up)*(t:ℂ)^2)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖(up-um)*(t:ℂ)^2*v‖+‖2*Complex.I*(v-1)‖)+‖(t:ℂ)^3*zp*(-Complex.I+(um-u0)*(t:ℂ)^2)‖)+
        ‖(t:ℂ)^3*zm*(-Complex.I+(u0-up)*(t:ℂ)^2)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul ((up-um)*(t:ℂ)^2) v]
        norm_num only [norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_I,hn]
        have h1 := mul_le_mul hd hvn (norm_nonneg v) (by norm_num : (0:ℝ) ≤ 1/2000)
        simp only [norm_mul,norm_pow,hn] at h1
        have h2 : t^3*‖zp‖*‖-Complex.I+(um-u0)*(t:ℂ)^2‖ ≤ (1/20:ℝ)^3*(1/20)*(2001/2000) := by gcongr
        have h3 : t^3*‖zm‖*‖-Complex.I+(u0-up)*(t:ℂ)^2‖ ≤ (1/20:ℝ)^3*(1/20)*(2001/2000) := by gcongr
        linarith
  have hi := norm_le_insert (scaledNumerator t up um u0 zp zm v) (2*Complex.I)
  norm_num only [norm_mul,Complex.norm_ofNat,Complex.norm_I] at hi
  linarith

theorem evaluation_det {k : ℝ} (xp xm x0 yp ym y0 : ℂ)
    (hp : fy k xp yp ≠ 0) (hm : fy k xm ym ≠ 0) (h0 : fy k x0 y0 ≠ 0) :
    (evaluationMatrix (residues k) ![(xp,yp),(xm,ym),(x0,y0)]).det =
      -((xp-xm)*y0+yp*(xm-x0)+ym*(x0-xp))/(fy k xp yp*fy k xm ym*fy k x0 y0) := by
  simp [Matrix.det_fin_three,evaluationMatrix,residues]
  field_simp [hp,hm,h0]; ring

theorem residue_lower {t : ℝ} {up um u0 zp zm v : ℂ}
    (ht : 0<t) (hb : t ≤ 1/20)
    (hup : ‖up‖ ≤ 1/10) (hum : ‖um‖ ≤ 1/10) (hu0 : ‖u0‖ ≤ 1/10)
    (hzp : ‖zp‖ ≤ 1/20) (hzm : ‖zm‖ ≤ 1/20) (hv : ‖v-1‖ ≤ 1/5) :
    3*t^2/400 < ‖(evaluationMatrix (residues (t⁻¹^2)) (points t up um u0 zp zm v)).det‖ := by
  have htn := (small_powers ht.le hb).1
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  obtain ⟨hpB,hpN⟩ := plusFy_bounds ht.le hb hup hzp
  obtain ⟨hmB,hmN⟩ := plusFy_bounds ht.le hb
    (by simpa using hum : ‖star um‖ ≤ 1/10) (by simpa using hzm : ‖star zm‖ ≤ 1/20)
  have h0B := centerFy_bound ht.le hb hu0 hv
  have h0N := centerFy_ne ht.le hb hu0 hv
  have hpEq := fy_plus_actual (ne_of_gt ht) up zp
  have hmEq : fy (t⁻¹^2) (-Complex.I+um*(t:ℂ)^2) (zm*(t:ℂ)^4) = star (plusFy t (star um) (star zm)) := by
    have he := congrArg star (fy_plus_actual (ne_of_gt ht) (star um) (star zm))
    simpa [fy] using he
  have h0Eq := fy_center_actual (ne_of_gt ht) u0 v
  have hp : fy (t⁻¹^2) (Complex.I+up*(t:ℂ)^2) (zp*(t:ℂ)^4) ≠ 0 := by rwa [hpEq]
  have hm : fy (t⁻¹^2) (-Complex.I+um*(t:ℂ)^2) (zm*(t:ℂ)^4) ≠ 0 := by rw [hmEq]; simpa using hmN
  have h0 : fy (t⁻¹^2) (u0*(t:ℂ)^2) ((t:ℂ)*v) ≠ 0 := by intro h; rw [h,mul_zero] at h0Eq; exact h0N h0Eq.symm
  rw [points,evaluation_det _ _ _ _ _ _ hp hm h0]
  have he : ((Complex.I+up*(t:ℂ)^2)-(-Complex.I+um*(t:ℂ)^2))*((t:ℂ)*v)+
      (zp*(t:ℂ)^4)*((-Complex.I+um*(t:ℂ)^2)-u0*(t:ℂ)^2)+
      (zm*(t:ℂ)^4)*(u0*(t:ℂ)^2-(Complex.I+up*(t:ℂ)^2)) =
      (t:ℂ)*scaledNumerator t up um u0 zp zm v := by unfold scaledNumerator; ring
  have hden : 0 < ‖fy (t⁻¹^2) (Complex.I+up*(t:ℂ)^2) (zp*(t:ℂ)^4)*
      fy (t⁻¹^2) (-Complex.I+um*(t:ℂ)^2) (zm*(t:ℂ)^4)*fy (t⁻¹^2) (u0*(t:ℂ)^2) ((t:ℂ)*v)‖ :=
    norm_pos_iff.mpr (mul_ne_zero (mul_ne_zero hp hm) h0)
  rw [he,norm_div,norm_neg,norm_mul,htn]
  apply (lt_div_iff₀ hden).mpr
  have h0norm := congrArg norm h0Eq
  rw [norm_mul,htn] at h0norm
  have hproduct : ‖fy (t⁻¹^2) (Complex.I+up*(t:ℂ)^2) (zp*(t:ℂ)^4)*
      fy (t⁻¹^2) (-Complex.I+um*(t:ℂ)^2) (zm*(t:ℂ)^4)*fy (t⁻¹^2) (u0*(t:ℂ)^2) ((t:ℂ)*v)‖*t ≤ 200 := by
    rw [norm_mul,norm_mul]
    calc
      _ = (‖fy (t⁻¹^2) (Complex.I+up*(t:ℂ)^2) (zp*(t:ℂ)^4)‖*
        ‖fy (t⁻¹^2) (-Complex.I+um*(t:ℂ)^2) (zm*(t:ℂ)^4)‖)*
        (t*‖fy (t⁻¹^2) (u0*(t:ℂ)^2) ((t:ℂ)*v)‖) := by ring
      _ = (‖plusFy t up zp‖*‖plusFy t (star um) (star zm)‖)*‖centerFy t u0 v‖ := by rw [h0norm,hpEq,hmEq,norm_star]
      _ ≤ ((5:ℝ)*5)*8 := by gcongr
      _ = _ := by norm_num
  have hnum := numerator_lower ht.le hb hup hum hu0 hzp hzm hv
  nlinarith only [hproduct,hnum,ht]

/-- Coordinate patch on the actual affine plane; its area inside the curve
remains a geometric identification, while its determinant bound is proved. -/
def patch (t : ℝ) : Set (Fin 3 → ℂ × ℂ) := {p |
  ‖((p 0).1-Complex.I)/(t:ℂ)^2‖ ≤ 1/10 ∧
  ‖((p 1).1+Complex.I)/(t:ℂ)^2‖ ≤ 1/10 ∧
  ‖(p 2).1/(t:ℂ)^2‖ ≤ 1/10 ∧
  ‖(p 0).2/(t:ℂ)^4‖ ≤ 1/20 ∧
  ‖(p 1).2/(t:ℂ)^4‖ ≤ 1/20 ∧
  ‖(p 2).2/(t:ℂ)-1‖ ≤ 1/5}

theorem patch_measurable (t : ℝ) : MeasurableSet (patch t) := by
  unfold patch; measurability

def gramConstant : ℝ := 243/960000000000

/-- The uniform actual residue Gram estimate from a single ordered product.
No six-permutation assertion or floating quadrature enters this theorem. -/
theorem uniform_integralGram (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0<t) (hb : t ≤ 1/20)
    (hf : ∀ i j, Integrable (fun p => star (residues (t⁻¹^2) i p)*residues (t⁻¹^2) j p) μ)
    (harea : (27/1000000:ℝ)*t^12 ≤ (Measure.pi (fun _ : Fin 3 => μ)).real (patch t)) :
    gramConstant*t^16 ≤ (integralGram μ (residues (t⁻¹^2))).det.re := by
  have htc : (t:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  have hd : ∀ p ∈ patch t, 3*t^2/400 ≤ ‖(evaluationMatrix (residues (t⁻¹^2)) p).det‖ := by
    intro p hp
    obtain ⟨hup,hum,hu0,hzp,hzm,hv⟩ := hp
    have h := residue_lower ht hb hup hum hu0 hzp hzm hv
    have he : points t (((p 0).1-Complex.I)/(t:ℂ)^2) (((p 1).1+Complex.I)/(t:ℂ)^2)
        ((p 2).1/(t:ℂ)^2) ((p 0).2/(t:ℂ)^4) ((p 1).2/(t:ℂ)^4) ((p 2).2/(t:ℂ)) = p := by
      funext i; fin_cases i <;> apply Prod.ext <;> simp [points] <;> field_simp [htc] <;> ring
    rw [he] at h
    exact h.le
  have h := gram_lower_from_product_patch μ (residues (t⁻¹^2)) hf (patch t)
    (patch_measurable t) (by positivity : 0 ≤ 3*t^2/400) hd
  norm_num only [Fintype.card_perm,Fintype.card_fin, Nat.factorial] at h
  have hm := mul_le_mul_of_nonneg_left harea (sq_nonneg (3*t^2/400))
  have he : (3*t^2/400)^2*((27/1000000:ℝ)*t^12) = 6*(gramConstant*t^16) := by
    unfold gramConstant; ring
  rw [he] at hm
  linarith only [hm,h]

theorem parameter_bounds {k : ℝ} (hk : 400 ≤ k) :
    0 < (Real.sqrt k)⁻¹ ∧ (Real.sqrt k)⁻¹ ≤ 1/20 ∧
      ((Real.sqrt k)⁻¹)⁻¹^2=k ∧ ((Real.sqrt k)⁻¹)^16=1/k^8 := by
  have hk0 : 0<k := by linarith
  have hs := Real.sqrt_pos.mpr hk0
  have h20 : (20:ℝ) ≤ Real.sqrt k := (Real.le_sqrt (by norm_num) hk0.le).mpr (by nlinarith)
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · simpa only [one_div] using (inv_le_inv₀ hs (by norm_num : (0:ℝ)<20)).mpr h20
  · simpa only [inv_inv] using Real.sq_sqrt hk0.le
  · rw [inv_pow,one_div]
    congr 1
    calc (Real.sqrt k)^16 = ((Real.sqrt k)^2)^8 := by ring
         _ = _ := by rw [Real.sq_sqrt hk0.le]

/-- Uniform k⁻⁸ estimate for the actual residue coefficient functions.
The finite measured-patch identification remains visible. -/
theorem uniform_integralGram_k (μ : Measure (ℂ × ℂ)) [IsFiniteMeasure μ]
    {k : ℝ} (hk : 400 ≤ k)
    (hf : ∀ i j, Integrable (fun p => star (residues k i p)*residues k j p) μ)
    (harea : (27/1000000:ℝ)*((Real.sqrt k)⁻¹)^12 ≤
      (Measure.pi (fun _ : Fin 3 => μ)).real (patch (Real.sqrt k)⁻¹)) :
    gramConstant/k^8 ≤ (integralGram μ (residues k)).det.re := by
  obtain ⟨ht,hb,he,hpow⟩ := parameter_bounds hk
  have h := uniform_integralGram μ ht hb (by simpa only [he] using hf) harea
  simpa only [he,hpow,mul_one_div] using h

end ArithCoh.Parshin.HodgeUniform
