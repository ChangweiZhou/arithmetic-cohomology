import RequestProject.Parshin.PrymFixedModelRealization.BasepointSurface
import RequestProject.Parshin.PrymDoubleConic.PolynomialCertificates

/-!
# Regular parameters at the actual pencil basepoints

For every geometric root of the frozen branch octavic in characteristic
zero, localize the actual affine surface ring at the evaluation kernel.
The two base sections form a regular sequence and generate the maximal
ideal. The simple-root condition is obtained from the existing exact
Bezout certificate, not supplied as an input.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
open Polynomial
variable {K : Type} [Field K] [CharZero K]

@[simp] theorem branch_eval (a : K) :
    (branch (K := K)).eval a = PrymDoubleConic.Certificates.octavic a := by
  simp [branch, PrymDoubleConic.Certificates.octavic]

@[simp] theorem branch_derivative_eval (a : K) :
    (branch (K := K)).derivative.eval a = PrymDoubleConic.Certificates.octavicDerivative a := by
  simp [branch, PrymDoubleConic.Certificates.octavicDerivative, derivative_mul,
    derivative_add, derivative_X_pow]
  ring

def coefficientPoint (a : K) : Plane (K := K) →+* K :=
  (evalRingHom a).comp (evalRingHom 0)

def point (a : K) (ha : (branch (K := K)).eval a = 0) : Surface (K := K) →+* K :=
  AdjoinRoot.lift (coefficientPoint a) 0 (by
    simp [surfaceEquation, coefficientPoint, translatedQuartic_eval_zero, ha])

@[simp] theorem point_q (a : K) (ha : (branch (K := K)).eval a = 0) : point a ha q = 0 := by
  simp [point, q, coefficientPoint]
@[simp] theorem point_y (a : K) (ha : (branch (K := K)).eval a = 0) : point a ha y = a := by
  simp [point, y, coefficientPoint]
@[simp] theorem point_w (a : K) (ha : (branch (K := K)).eval a = 0) : point a ha w = 0 := by
  simp [point, w]

def pointIdeal (a : K) (ha : (branch (K := K)).eval a = 0) : Ideal (Surface (K := K)) :=
  RingHom.ker (point a ha)

instance pointIdeal_prime (a : K) (ha : (branch (K := K)).eval a = 0) :
    (pointIdeal a ha).IsPrime := RingHom.ker_isPrime _

abbrev LocalSurface (a : K) (ha : (branch (K := K)).eval a = 0) :=
  Localization.AtPrime (pointIdeal a ha)

def localQ (a : K) (ha : (branch (K := K)).eval a = 0) : LocalSurface a ha :=
  algebraMap (Surface (K := K)) _ q
def localW (a : K) (ha : (branch (K := K)).eval a = 0) : LocalSurface a ha :=
  algebraMap (Surface (K := K)) _ w

theorem pointIdeal_generators (a : K) (ha : (branch (K := K)).eval a = 0) :
    pointIdeal a ha = Ideal.span {y - AdjoinRoot.of (surfaceEquation (K := K)) (C (C a)), q, w} := by
  apply le_antisymm
  · intro b hb
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective b
    change point a ha (AdjoinRoot.mk (surfaceEquation (K := K)) P) = 0 at hb
    have he : ((P.eval 0).eval 0).eval a = 0 := by
      change AdjoinRoot.lift (coefficientPoint a) 0 _ (AdjoinRoot.mk (surfaceEquation (K := K)) P) = 0 at hb
      rw [AdjoinRoot.lift_mk] at hb
      have hh : P.eval₂ (coefficientPoint a) 0 = coefficientPoint a (P.eval 0) := by
        simpa only [map_zero] using Polynomial.eval₂_at_apply (p := P) (coefficientPoint a) 0
      rw [hh] at hb
      exact hb
    obtain ⟨v, u, h⟩ := Ideal.mem_span_pair.mp
      ((Polynomial.mem_span_C_X_sub_C_X_sub_C_iff_eval_eval_eq_zero
        (a := a) (b := (0 : Polynomial K)) (P := P.eval 0)).mpr he)
    simp only [C_0, sub_zero] at h
    obtain ⟨d, hd⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := P) (a := (0 : Plane (K := K)))
    simp only [C_0, sub_zero] at hd
    have hP : P = C (v * C (X - C a) + u * X) + X*d := by
      rw [← h] at hd
      linear_combination hd
    change AdjoinRoot.mk (surfaceEquation (K := K)) P ∈ _
    rw [hP, map_add, map_mul, AdjoinRoot.mk_C]
    change AdjoinRoot.of (surfaceEquation (K := K))
        (v * C (X - C a) + u * X) + w * AdjoinRoot.mk (surfaceEquation (K := K)) d ∈ _
    simp only [map_add, map_mul, map_sub]
    apply Ideal.add_mem
    · apply Ideal.add_mem
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [y]))
      · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [q]))
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · rw [Ideal.span_le]
    intro b hb
    rcases hb with rfl | hb
    · change point a ha (y - AdjoinRoot.of (surfaceEquation (K := K)) (C (C a))) = 0
      simp [point, y, coefficientPoint]
    · rcases hb with rfl | hb
      · exact point_q a ha
      · simpa only [Set.mem_singleton_iff] using hb ▸ point_w a ha

def rootSlope (a : K) : Polynomial K := branch /ₘ (X - C a)

theorem rootSlope_relation (a : K) (ha : (branch (K := K)).eval a = 0) :
    (X - C a) * rootSlope a = branch := by
  rw [rootSlope, X_sub_C_mul_divByMonic_eq_sub_modByMonic,
    modByMonic_X_sub_C_eq_C_eval, ha, C_0, sub_zero]

theorem rootSlope_eval (a : K) : (rootSlope a).eval a = branch.derivative.eval a := by
  have h := congrArg (fun p : Polynomial K => p.eval a)
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative (branch (K := K)) a)
  simpa [rootSlope] using h

theorem rootSlope_eval_ne_zero (a : K) (ha : (branch (K := K)).eval a = 0) :
    (rootSlope a).eval a ≠ 0 := by
  rw [rootSlope_eval, branch_derivative_eval]
  exact PrymDoubleConic.Certificates.branch_derivative_nonzero (by simpa using ha)

def quarticRemainder : Plane (K := K) :=
  X^3 + C (4 * X^2 + X)*X^2 + C (6 * X^4 + 3 * X^3)*X +
    C (4 * X^6 + 3 * X^5 + 2 * X)

theorem translatedQuartic_difference : translatedQuartic (K := K) =
    C branch + X*quarticRemainder := by
  dsimp [translatedQuartic, branch, quarticRemainder]
  simp only [map_add, map_mul, map_pow, map_one, Polynomial.C_ofNat]
  ring

theorem surface_slope_identity (a : K) (ha : (branch (K := K)).eval a = 0) :
    (y - AdjoinRoot.of (surfaceEquation (K := K)) (C (C a))) *
        AdjoinRoot.of (surfaceEquation (K := K)) (C (rootSlope a)) =
      w^2 - q*AdjoinRoot.of (surfaceEquation (K := K)) quarticRemainder := by
  have hr := congrArg (fun p : Polynomial K =>
    AdjoinRoot.of (surfaceEquation (K := K)) (C p)) (rootSlope_relation a ha)
  have hs : (w (K := K))^2 - AdjoinRoot.of (surfaceEquation (K := K)) translatedQuartic = 0 := by
    have hh := AdjoinRoot.eval₂_root (surfaceEquation (K := K))
    simp only [surfaceEquation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at hh
    exact hh
  rw [translatedQuartic_difference, map_add, map_mul] at hs
  change AdjoinRoot.of (surfaceEquation (K := K)) (C ((X - C a) * rootSlope a)) =
    AdjoinRoot.of (surfaceEquation (K := K)) (C branch) at hr
  simp only [map_mul, map_sub] at hr
  change _ = _ at hr
  change _ = _ at hs
  dsimp [y, w, q] at hs ⊢
  linear_combination hr - hs

/-- Both base sections generate the actual local maximal ideal. -/
theorem local_maximalIdeal (a : K) (ha : (branch (K := K)).eval a = 0) :
    IsLocalRing.maximalIdeal (LocalSurface a ha) = Ideal.span {localQ a ha, localW a ha} := by
  let φ := algebraMap (Surface (K := K)) (LocalSurface a ha)
  let J : Ideal (LocalSurface a ha) := Ideal.span {localQ a ha, localW a ha}
  have hu : IsUnit (φ (AdjoinRoot.of (surfaceEquation (K := K)) (C (rootSlope a)))) := by
    apply IsLocalization.map_units (M := (pointIdeal a ha).primeCompl)
      (LocalSurface a ha) ⟨_, ?_⟩
    change point a ha (AdjoinRoot.of (surfaceEquation (K := K)) (C (rootSlope a))) ≠ 0
    simpa [point, coefficientPoint] using rootSlope_eval_ne_zero a ha
  have hy : φ (y - AdjoinRoot.of (surfaceEquation (K := K)) (C (C a))) ∈ J := by
    rw [← Ideal.unit_mul_mem_iff_mem J hu, mul_comm, ← map_mul,
      surface_slope_identity a ha, map_sub, map_pow, map_mul]
    apply J.sub_mem
    · rw [pow_two]
      exact J.mul_mem_left _ (Ideal.subset_span (by simp [localW, φ]))
    · exact J.mul_mem_right _ (Ideal.subset_span (by simp [localQ, φ]))
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  change Ideal.map φ (pointIdeal a ha) = J
  have hgen := congrArg (Ideal.map φ) (pointIdeal_generators a ha)
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton] at hgen
  rw [hgen]
  apply le_antisymm
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact hy
    · rcases hz with rfl | hz
      · exact Ideal.subset_span (by simp [localQ, φ])
      · simpa only [Set.mem_singleton_iff] using hz ▸
          Ideal.subset_span (by simp [localW, φ])
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with rfl | hz
    · exact Ideal.subset_span (by simp [localQ, φ])
    · simpa only [Set.mem_singleton_iff] using hz ▸
        Ideal.subset_span (by simp [localW, φ])

private theorem regularPair_localize {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (Q W : R) (h : RegularPencilPair Q W) :
    RegularPencilPair (algebraMap R S Q) (algebraMap R S W) where
  first_regular := by
    intro z hz
    obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj M z
    have hb : algebraMap R S (Q*b) = 0 := by
      rw [map_mul, ← hd]
      calc
        _ = (algebraMap R S Q*z)*algebraMap R S d := by ring
        _ = 0 := by rw [hz, zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M S _).mp hb
    have hmb : (m : R)*b = 0 := h.first_regular _ (by simpa [mul_left_comm] using hm)
    have hb0 : algebraMap R S b = 0 :=
      (IsLocalization.map_eq_zero_iff M S b).mpr ⟨m, hmb⟩
    exact (IsLocalization.map_units S d).mul_right_cancel (by simpa [hb0] using hd)
  second_regular := by
    intro z hz
    let I : Ideal R := Ideal.span {Q}
    have hmap : I.map (algebraMap R S) = Ideal.span {algebraMap R S Q} := by
      simp [I, Ideal.map_span]
    obtain ⟨⟨b, d⟩, hd⟩ := IsLocalization.surj M z
    have hb : algebraMap R S (b*W) ∈ I.map (algebraMap R S) := by
      rw [map_mul, ← hd, hmap]
      convert (Ideal.span {algebraMap R S Q}).mul_mem_right (algebraMap R S d) hz using 1 <;> ring
    obtain ⟨m, hm, hmb⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I _).mp hb
    have hI : m*b ∈ I := h.second_regular _ (by simpa [I, mul_assoc] using hmb)
    have hbI : algebraMap R S b ∈ I.map (algebraMap R S) :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I b).mpr ⟨m, hm, hI⟩
    rw [hmap] at hbI
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S d)).mp
      (by simpa [mul_comm] using hd ▸ hbI)

def localRegularPair (a : K) (ha : (branch (K := K)).eval a = 0) :
    RegularPencilPair (localQ a ha) (localW a ha) :=
  regularPair_localize (S := LocalSurface a ha) (pointIdeal a ha).primeCompl
    q w surfaceRegularPair

/-- A regular sequence generating the maximal ideal of the actual
surface local ring: the basepoint parameter condition required by M12. -/
theorem basepoint_regular_parameters (a : K) (ha : (branch (K := K)).eval a = 0) :
    RegularPencilPair (localQ a ha) (localW a ha) ∧
      IsLocalRing.maximalIdeal (LocalSurface a ha) = Ideal.span {localQ a ha, localW a ha} :=
  ⟨localRegularPair a ha, local_maximalIdeal a ha⟩

def basepointReesPresentation (a : K) (ha : (branch (K := K)).eval a = 0) :
    (MvPolynomial (Fin 2) (LocalSurface a ha) ⧸
      Ideal.span {pencilIncidenceRelation (localQ a ha) (localW a ha)}) ≃ₐ[LocalSurface a ha]
        reesAlgebra (pencilIdeal (localQ a ha) (localW a ha)) :=
  regularPencilReesPresentation _ _ (localRegularPair a ha)

end ArithCoh.Parshin.PrymFixedModelRealization.Basepoints
