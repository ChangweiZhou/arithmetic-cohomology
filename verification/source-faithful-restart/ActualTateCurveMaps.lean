import ActualTateQuotientMaps
import TateCurvesTheta.TateCurve.TateUniformization
import TateCurvesTheta.TateCurve.TatePointOnCurve
import ActualTwoTorsionCover

/-!
Actual Tate coordinate points and the two dual maps of their point groups.
The Weierstrass membership input to Tate uniformization is discharged by
the proved `tatePoint_mem'`, not assumed as an interface hypothesis.
The source library's TameResidueChar restriction (norm(2)=1 and 12≠0)
is retained explicitly. A point-group map is not by itself an algebraic
curve morphism: the identification of its pullback with our covering
coordinate algebra remains a separate geometric obligation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.ActualTateCurveMaps

open TateCurvesTheta

universe u v
variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
variable (S Q : TateParameter K) (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q)

local instance : DecidableEq K := Classical.decEq K

abbrev Points (T : TateParameter K) := Multiplicative T.tateCurve.toAffine.Point

def point (T : TateParameter K) (h12 : TameResidueChar K) (a : Kˣ) :
    T.tateCurve.toAffine.Point :=
  T.tatePoint (fun _ ha => T.tatePoint_mem' h12.2 ha) h12 a

def uniformization (T : TateParameter K) (h12 : TameResidueChar K) :
    T.AnalyticQuotient ≃* Points T := by
  classical
  exact T.tateUniformization (fun _ ha => T.tatePoint_mem' h12.2 ha) h12

@[simp] lemma uniformization_mk (T : TateParameter K) (a : Kˣ) :
    uniformization T h12 (T.toAnalyticQuotient a) = Multiplicative.ofAdd (point T h12 a) := by
  classical
  exact T.tateUniformization_apply_mk _ h12 a

@[simp] lemma uniformization_symm_point (T : TateParameter K) (a : Kˣ) :
    (uniformization T h12).symm (Multiplicative.ofAdd (point T h12 a)) =
      T.toAnalyticQuotient a := by
  rw [← uniformization_mk, MulEquiv.symm_apply_apply]

def covering (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q) : Points S →* Points Q :=
  (uniformization Q h12).toMonoidHom.comp
    ((ActualTateQuotientMaps.covering S Q hsq).comp (uniformization S h12).symm.toMonoidHom)

def dual (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q) : Points Q →* Points S :=
  (uniformization S h12).toMonoidHom.comp
    ((ActualTateQuotientMaps.dual S Q hsq).comp (uniformization Q h12).symm.toMonoidHom)

@[simp] lemma covering_point (a : Kˣ) :
    covering S Q h12 hsq (Multiplicative.ofAdd (point S h12 a)) =
      Multiplicative.ofAdd (point Q h12 (a ^ 2)) := by
  change uniformization Q h12 (ActualTateQuotientMaps.covering S Q hsq
    ((uniformization S h12).symm (Multiplicative.ofAdd (point S h12 a)))) = _
  rw [uniformization_symm_point, ActualTateQuotientMaps.covering_mk, uniformization_mk]

@[simp] lemma dual_point (a : Kˣ) :
    dual S Q h12 hsq (Multiplicative.ofAdd (point Q h12 a)) =
      Multiplicative.ofAdd (point S h12 a) := by
  change uniformization S h12 (ActualTateQuotientMaps.dual S Q hsq
    ((uniformization Q h12).symm (Multiplicative.ofAdd (point Q h12 a)))) = _
  rw [uniformization_symm_point, ActualTateQuotientMaps.dual_mk, uniformization_mk]

lemma dual_covering (P : Points S) : dual S Q h12 hsq (covering S Q h12 hsq P) = P ^ 2 := by
  simp only [dual, covering, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rw [ActualTateQuotientMaps.dual_covering, map_pow, MulEquiv.apply_symm_apply]

lemma covering_dual (P : Points Q) : covering S Q h12 hsq (dual S Q h12 hsq P) = P ^ 2 := by
  simp only [dual, covering, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rw [ActualTateQuotientMaps.covering_dual, map_pow, MulEquiv.apply_symm_apply]

lemma dual_surjective : Function.Surjective (dual S Q h12 hsq) :=
  (uniformization S h12).surjective.comp
    ((ActualTateQuotientMaps.dual_surjective S Q hsq).comp (uniformization Q h12).symm.surjective)

lemma covering_surjective [IsAlgClosed K] : Function.Surjective (covering S Q h12 hsq) :=
  (uniformization Q h12).surjective.comp
    ((ActualTateQuotientMaps.covering_surjective S Q hsq).comp
      (uniformization S h12).symm.surjective)

def selectedPoint (h12 : TameResidueChar K) : Q.tateCurve.toAffine.Point := point Q h12 S.q

lemma selectedPoint_ne_zero (hsq : S.q ^ 2 = Q.q) : selectedPoint S Q h12 ≠ 0 := by
  intro h
  exact ActualTateQuotientMaps.root_notMem_target S Q hsq
    ((Q.tatePoint_eq_zero_iff (fun _ ha => Q.tatePoint_mem' h12.2 ha) h12).mp h)

lemma selectedPoint_double (hsq : S.q ^ 2 = Q.q) :
    selectedPoint S Q h12 + selectedPoint S Q h12 = 0 := by
  have h := congrArg (uniformization Q h12) (ActualTateQuotientMaps.dualKernelPoint_sq S Q hsq)
  rw [map_pow, map_one] at h
  rw [ActualTateQuotientMaps.dualKernelPoint, uniformization_mk] at h
  change Multiplicative.ofAdd (point Q h12 S.q) * Multiplicative.ofAdd (point Q h12 S.q) = 1
  simpa only [pow_two] using h

lemma selectedPoint_neg (hsq : S.q ^ 2 = Q.q) :
    selectedPoint S Q h12 = -(selectedPoint S Q h12) :=
  add_eq_zero_iff_eq_neg.mp (selectedPoint_double S Q h12 hsq)

lemma dual_eq_one_iff (P : Points Q) :
    dual S Q h12 hsq P = 1 ↔
      P = 1 ∨ P = Multiplicative.ofAdd (selectedPoint S Q h12) := by
  constructor
  · intro h
    have hh : ActualTateQuotientMaps.dual S Q hsq ((uniformization Q h12).symm P) = 1 := by
      apply (uniformization S h12).injective
      change dual S Q h12 hsq P = uniformization S h12 1
      rw [h, map_one]
    rcases (ActualTateQuotientMaps.dual_eq_one_iff S Q hsq _).mp hh with hx | hx
    · left
      calc
        P = uniformization Q h12 ((uniformization Q h12).symm P) :=
          ((uniformization Q h12).apply_symm_apply P).symm
        _ = 1 := by rw [hx, map_one]
    · right
      calc
        P = uniformization Q h12 ((uniformization Q h12).symm P) :=
          ((uniformization Q h12).apply_symm_apply P).symm
        _ = Multiplicative.ofAdd (selectedPoint S Q h12) := by
          rw [hx, ActualTateQuotientMaps.dualKernelPoint, uniformization_mk]
          rfl
  · rintro (rfl | rfl)
    · exact map_one _
    · change dual S Q h12 hsq (Multiplicative.ofAdd (point Q h12 S.q)) = 1
      rw [dual_point, ← uniformization_mk, S.toAnalyticQuotient_q, map_one]

lemma selectedPoint_equation (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q) :
    Q.tateCurve.toAffine.Equation (Q.X S.q) (Q.Y S.q) :=
  Q.tatePoint_mem' h12.2
    (Q.qzpow_mul_ne_one_of_notMem (ActualTateQuotientMaps.root_notMem_target S Q hsq))

lemma selectedPoint_coordinates (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q) :
    2 * Q.Y S.q + Q.tateCurve.a₁ * Q.X S.q + Q.tateCurve.a₃ = 0 := by
  have hn := selectedPoint_neg S Q h12 hsq
  have hsome := Q.tatePoint_of_notMem (fun _ ha => Q.tatePoint_mem' h12.2 ha) h12
    (ActualTateQuotientMaps.root_notMem_target S Q hsq)
  change point Q h12 S.q = -(point Q h12 S.q) at hn
  rw [point, hsome, WeierstrassCurve.Affine.Point.neg_some,
    WeierstrassCurve.Affine.Point.some.injEq] at hn
  have hy := hn.2
  dsimp only [WeierstrassCurve.Affine.negY] at hy
  linear_combination hy

/-- The finite etale covering algebra is now instantiated at the actual
Tate curve and the actual point represented by sqrt(q). -/
abbrev Cover := ActualTwoTorsionCover.Cover Q.tateCurve.toAffine (Q.X S.q) (Q.Y S.q)

instance finite : Module.Finite Q.tateCurve.toAffine.CoordinateRing (Cover S Q) := inferInstance

lemma cover_etale (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q) :
    Algebra.Etale Q.tateCurve.toAffine.CoordinateRing (Cover S Q) := by
  haveI := Q.tateCurve_isElliptic h12.2
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := h12.1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact ActualTwoTorsionCover.etale _ _ _ h2
    (selectedPoint_equation S Q h12 hsq) (selectedPoint_coordinates S Q h12 hsq)

lemma cover_geometric_fibre_exactly_two (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q)
    (Ω : Type v) [Field Ω] [IsAlgClosed Ω] [Algebra Q.tateCurve.toAffine.CoordinateRing Ω] :
    ∃ φ ψ : Cover S Q →ₐ[Q.tateCurve.toAffine.CoordinateRing] Ω,
      φ ≠ ψ ∧ ∀ χ, χ = φ ∨ χ = ψ := by
  haveI := Q.tateCurve_isElliptic h12.2
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have := h12.1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  exact ActualTwoTorsionCover.geometric_fibre_exactly_two _ _ _ h2
    (selectedPoint_equation S Q h12 hsq) (selectedPoint_coordinates S Q h12 hsq) Ω

lemma cover_selectedPoint_in_second_chart (h12 : TameResidueChar K) (hsq : S.q ^ 2 = Q.q) :
    IsUnit (ActualTwoTorsionCover.selectedPoint Q.tateCurve.toAffine (Q.X S.q) (Q.Y S.q)
      (selectedPoint_equation S Q h12 hsq)
      (ActualTwoTorsionCover.cofactor Q.tateCurve.toAffine (Q.X S.q) (Q.Y S.q))) := by
  haveI := Q.tateCurve_isElliptic h12.2
  exact ActualTwoTorsionCover.selectedPoint_in_second_chart _ _ _
    (selectedPoint_equation S Q h12 hsq) (selectedPoint_coordinates S Q h12 hsq)

end Iut.SourceFaithful.ActualTateCurveMaps
