import RequestProject.Parshin.PrymFixedModelRealization.ReesPencil
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Ideal

/-!
# The base ideal on the actual affine double plane

On the chart `Z = 1`, use `Q = x - y²` and retain `y,w`. The ring below is
the hypersurface `w² = f(Q + y²,y,1)`, not the ambient complete-intersection
ring of the pencil. Regularity is proved for the base ideal `(Q,w)` in
this hypersurface ring and then supplies its Rees presentation.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 100000

namespace ArithCoh.Parshin.PrymFixedModelRealization.Basepoints

open Polynomial
private theorem polynomial_monic_regular_mod_constant {B : Type*} [CommRing B]
    (q : B) (f : Polynomial B) (hf : f.Monic) (b : Polynomial B)
    (hb : b * f ∈ Ideal.span ({Polynomial.C q} : Set (Polynomial B))) :
    b ∈ Ideal.span ({Polynomial.C q} : Set (Polynomial B)) := by
  let J : Ideal B := Ideal.span ({q} : Set B)
  let π : B →+* B ⧸ J := Ideal.Quotient.mk J
  let φ : Polynomial B →+* Polynomial (B ⧸ J) := Polynomial.mapRingHom π
  have hker : RingHom.ker φ = Ideal.span ({Polynomial.C q} : Set (Polynomial B)) := by
    dsimp [φ, π, J]
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
  have hbf : φ (b * f) = 0 := by
    have hm : b * f ∈ RingHom.ker φ := by rw [hker]; exact hb
    exact hm
  rw [map_mul] at hbf
  have hb0 : φ b = 0 := (hf.map π).mul_left_eq_zero_iff.mp hbf
  have hm : b ∈ RingHom.ker φ := hb0
  rwa [hker] at hm

variable {K : Type} [Field K]

abbrev Plane := Polynomial (Polynomial K)

def branch : Polynomial K :=
  X^8 + X^7 + X^4 + 3 * X^3 + 3 * X + 1

def translatedQuartic : Plane (K := K) :=
  (X + C (X^2))^4 + (X + C (X^2))^3 * C X +
    2 * (X + C (X^2)) * C X + C (X^4 + X^3 + 3 * X + 1)

def surfaceEquation : Polynomial (Plane (K := K)) :=
  X^2 - C translatedQuartic

abbrev Surface := AdjoinRoot (surfaceEquation (K := K))

def q : Surface (K := K) := AdjoinRoot.of (surfaceEquation (K := K)) X
def y : Surface (K := K) := AdjoinRoot.of (surfaceEquation (K := K)) (C X)
def w : Surface (K := K) := AdjoinRoot.root (surfaceEquation (K := K))
def x : Surface (K := K) := q + y^2

theorem surfaceEquation_monic : (surfaceEquation (K := K)).Monic :=
  Polynomial.monic_X_pow_sub_C _ (by decide)

theorem translatedQuartic_eval_zero :
    (translatedQuartic (K := K)).eval 0 = branch := by
  simp [translatedQuartic, branch]
  ring

theorem surface_relation : (w (K := K))^2 =
    x^4 + x^3*y + 2*x*y + y^4 + y^3 + 3*y + 1 := by
  have h := AdjoinRoot.eval₂_root (surfaceEquation (K := K))
  simp only [surfaceEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  have hf : AdjoinRoot.of (surfaceEquation (K := K)) translatedQuartic =
      x^4 + x^3*y + 2*x*y + y^4 + y^3 + 3*y + 1 := by
    simp only [translatedQuartic, x, q, y, map_add, map_mul, map_pow, map_one, map_ofNat]
    ring
  exact sub_eq_zero.mp (hf ▸ h)

theorem q_eq_x_sub_y_sq : q (K := K) = x - y^2 := by
  dsimp [x]
  ring

private theorem branch_ne_zero : (branch (K := K)) ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial K => p.eval 0) h
  simp [branch] at this

private def reduceQ : Polynomial (Plane (K := K)) →+* Polynomial (Polynomial K) :=
  Polynomial.mapRingHom (Polynomial.evalRingHom 0)

private theorem reduceQ_kernel :
    RingHom.ker (reduceQ (K := K)) = Ideal.span {C (X : Plane (K := K))} := by
  rw [reduceQ, Polynomial.ker_mapRingHom, Polynomial.ker_evalRingHom]
  simp only [C_0, sub_zero, Ideal.map_span, Set.image_singleton]

private theorem reduceQ_equation :
    reduceQ (surfaceEquation (K := K)) = X^2 - C branch := by
  simp [reduceQ, surfaceEquation, Polynomial.map_sub, translatedQuartic_eval_zero]

private theorem reduced_w_regular (b : Polynomial (Polynomial K))
    (hb : b * X ∈ Ideal.span {X^2 - C (branch (K := K))}) :
    b ∈ Ideal.span {X^2 - C (branch (K := K))} := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hb
  have he := congrArg (fun p : Polynomial (Polynomial K) => p.eval 0) hd
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, zero_pow (show (2 : ℕ) ≠ 0 by decide),
    zero_sub, mul_zero] at he
  have hd0 : d.eval 0 = 0 := by
    exact (mul_eq_zero.mp he).resolve_right (neg_ne_zero.mpr branch_ne_zero)
  obtain ⟨e, he⟩ := (Polynomial.X_dvd_iff (f := d)).mpr (by simpa only [Polynomial.coeff_zero_eq_eval_zero] using hd0)
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨e, ?_⟩
  apply mul_right_cancel₀ (show (X : Polynomial (Polynomial K)) ≠ 0 from X_ne_zero)
  rw [← hd, he]
  ring

/-- `Q` is a nonzerodivisor on the actual double-plane surface. -/
theorem q_regular : ∀ a : Surface (K := K), q*a = 0 → a = 0 := by
  intro a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  intro hb
  have hb' : C (X : Plane (K := K)) * b ∈ Ideal.span {(surfaceEquation (K := K))} := by
    have hh : AdjoinRoot.mk (surfaceEquation (K := K)) (C (X : Plane (K := K)) * b) = 0 := by
      rw [map_mul, AdjoinRoot.mk_C]
      exact hb
    exact (Ideal.mem_span_singleton (x := C (X : Plane (K := K)) * b)
      (y := surfaceEquation (K := K))).mpr ((AdjoinRoot.mk_eq_zero
        (f := surfaceEquation (K := K)) (g := C (X : Plane (K := K)) * b)).mp hh)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb'
  have hc' : c * (surfaceEquation (K := K)) ∈
      (Ideal.span {C (X : Plane (K := K))} : Ideal (Polynomial (Plane (K := K)))) := by
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨b, ?_⟩
    calc
      b * C (X : Plane (K := K)) = C (X : Plane (K := K)) * b := by ring
      _ = c * (surfaceEquation (K := K)) := hc.symm
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
    (polynomial_monic_regular_mod_constant X (surfaceEquation (K := K)) surfaceEquation_monic c hc')
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨d, ?_⟩
  apply mul_right_cancel₀ (show C (X : Plane (K := K)) ≠ 0 from C_ne_zero.mpr X_ne_zero)
  calc
    _ = c * (surfaceEquation (K := K)) := by rw [← hd]; ring
    _ = C (X : Plane (K := K)) * b := hc
    _ = b * C (X : Plane (K := K)) := by ring

/-- `w` is a nonzerodivisor modulo `Q` on that same surface. -/
theorem w_regular_mod_q (b : Surface (K := K))
    (hb : b*w ∈ Ideal.span {q}) : b ∈ Ideal.span {q} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨b₀, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c₀, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hzero : AdjoinRoot.mk (surfaceEquation (K := K))
      (b₀*X - c₀*C (X : Plane (K := K))) = 0 := by
    simpa [q, w, AdjoinRoot.root, AdjoinRoot.of, AdjoinRoot.mk, map_sub, map_mul]
      using sub_eq_zero.mpr hc.symm
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hm : reduceQ b₀ * X ∈ Ideal.span {X^2 - C (branch (K := K))} := by
    apply Ideal.mem_span_singleton'.mpr
    refine ⟨reduceQ d, ?_⟩
    have he := congrArg (reduceQ (K := K)) hd
    simpa [reduceQ, surfaceEquation, Polynomial.map_sub, translatedQuartic_eval_zero] using he
  obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (reduced_w_regular _ hm)
  let e₀ : Polynomial (Plane (K := K)) := e.map Polynomial.C
  have he₀ : reduceQ e₀ = e := by
    dsimp [e₀, reduceQ]
    rw [Polynomial.map_map]
    have hid : (Polynomial.evalRingHom (0 : Polynomial K)).comp Polynomial.C = RingHom.id (Polynomial K) := by
      apply RingHom.ext
      intro z
      change (Polynomial.C z).eval 0 = z
      exact Polynomial.eval_C
    rw [hid, Polynomial.map_id]
  have hk : b₀ - e₀*(surfaceEquation (K := K)) ∈ Ideal.span {C (X : Plane (K := K))} := by
    rw [← reduceQ_kernel]
    change reduceQ (b₀ - e₀*(surfaceEquation (K := K))) = 0
    rw [map_sub (reduceQ (K := K)), map_mul (reduceQ (K := K)), he₀, reduceQ_equation, he, sub_self]
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.mp hk
  apply Ideal.mem_span_singleton'.mpr
  refine ⟨AdjoinRoot.mk (surfaceEquation (K := K)) g, ?_⟩
  have hg' := congrArg (AdjoinRoot.mk (surfaceEquation (K := K))) hg
  simpa only [q, AdjoinRoot.of, RingHom.comp_apply, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero] using hg'

/-- The base ideal regularity is produced by the frozen equations, with
no geometric regularity hypothesis. -/
def surfaceRegularPair : RegularPencilPair (q (K := K)) w where
  first_regular := q_regular
  second_regular := w_regular_mod_q

/-- The existing Rees consumer is now instantiated on the base ideal in
the actual surface ring, rather than on its ambient defining equations. -/
def surfaceReesPresentation :
    (MvPolynomial (Fin 2) (Surface (K := K)) ⧸
      Ideal.span {pencilIncidenceRelation (q (K := K)) (w (K := K))}) ≃ₐ[Surface (K := K)]
        reesAlgebra (pencilIdeal (q (K := K)) (w (K := K))) :=
  regularPencilReesPresentation _ _ surfaceRegularPair

end ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
