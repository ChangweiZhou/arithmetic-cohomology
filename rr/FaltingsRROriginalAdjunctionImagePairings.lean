import FaltingsRRActualDualRowDeterminant

/-! SOURCE ONLY / UNCOMPILED. The TWO original five-term rows induce
pairings on their actual image spaces. These are evaluations on the retained
original row sections, not extra perfect-pairing data. The six row-adjoint
identities below follow from the four original arrow identities. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open Module ArithCoh.DRR.InsertionMaps ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalAdjunctionImagePairings
variable {A0 B0 Q A1 B1 D0 E0 W D1 E1 : Type*}
  [AddCommGroup A0] [Module ℂ A0] [FiniteDimensional ℂ A0]
  [AddCommGroup B0] [Module ℂ B0] [FiniteDimensional ℂ B0]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A1] [Module ℂ A1] [FiniteDimensional ℂ A1]
  [AddCommGroup B1] [Module ℂ B1] [FiniteDimensional ℂ B1]
  [AddCommGroup D0] [Module ℂ D0] [FiniteDimensional ℂ D0]
  [AddCommGroup E0] [Module ℂ E0] [FiniteDimensional ℂ E0]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup D1] [Module ℂ D1] [FiniteDimensional ℂ D1]
  [AddCommGroup E1] [Module ℂ E1] [FiniteDimensional ℂ E1]
  (f : A0 →ₗ[ℂ] B0) (q : B0 →ₗ[ℂ] Q) (δ : Q →ₗ[ℂ] A1) (h : A1 →ₗ[ℂ] B1)
  (hf : Function.Injective f) (h0 : Function.Exact f q)
  (hQ : Function.Exact q δ) (h1 : Function.Exact δ h) (hh : Function.Surjective h)
  (f' : D0 →ₗ[ℂ] E0) (q' : E0 →ₗ[ℂ] W) (δ' : W →ₗ[ℂ] D1) (h' : D1 →ₗ[ℂ] E1)
  (hf' : Function.Injective f') (h0' : Function.Exact f' q')
  (hQ' : Function.Exact q' δ') (h1' : Function.Exact δ' h') (hh' : Function.Surjective h')
  (PA0 : E1 →ₗ[ℂ] Module.Dual ℂ A0) (PB0 : D1 →ₗ[ℂ] Module.Dual ℂ B0)
  (PQ : W →ₗ[ℂ] Module.Dual ℂ Q) (PA1 : E0 →ₗ[ℂ] Module.Dual ℂ A1)
  (PB1 : D0 →ₗ[ℂ] Module.Dual ℂ B1)
  (ε0 εQ εδ ε1 : ℕ)
  (hfAdj : ∀ y x, PB0 y (f x) = (-1 : ℂ)^ε0 * PA0 (h' y) x)
  (hqAdj : ∀ w b, PQ w (q b) = (-1 : ℂ)^εQ * PB0 (δ' w) b)
  (hδAdj : ∀ y x, PQ (q' y) x = (-1 : ℂ)^εδ * PA1 y (δ x))
  (hhAdj : ∀ y x, PA1 (f' y) x = (-1 : ℂ)^ε1 * PB1 y (h x))
local notation "R0" => firstImageRow f q hf h0
local notation "RQ" => middleImageRow q δ hQ
local notation "R1" => lastImageRow δ h h1 hh
local notation "T0" => firstImageRow f' q' hf' h0'
local notation "TQ" => middleImageRow q' δ' hQ'
local notation "T1" => lastImageRow δ' h' h1' hh'
local notation "U" => LinearMap.range q
local notation "V" => LinearMap.range δ
local notation "U'" => LinearMap.range q'
local notation "V'" => LinearMap.range δ'
variable (s0 : (firstImageRow f q hf h0).Section) (t0 : (firstImageRow f' q' hf' h0').Section)

include PB0 s0 in
/-- The original B0 pairing evaluated on the actual section of range(q). -/
def imageU : V' →ₗ[ℂ] Module.Dual ℂ U :=
  s0.val.dualMap.comp (PB0.comp (LinearMap.range δ').subtype)
include PA1 t0 in
/-- The original A1 pairing evaluated on the actual section of range(q'). -/
def imageV : U' →ₗ[ℂ] Module.Dual ℂ V :=
  ((LinearMap.range δ).subtype.dualMap : Module.Dual ℂ A1 →ₗ[ℂ] Module.Dual ℂ V).comp
    (PA1.comp (t0.val : U' →ₗ[ℂ] E0))

include hfAdj h1' in
/-- An actual dual boundary annihilates the first primal image. -/
theorem imageU_descends (v : V') (b : B0) :
    PB0 (v : D1) b = imageU f q hf h0 δ' PB0 s0 v (q.rangeRestrict b) := by
  obtain ⟨w, hw⟩ := v.property
  have hv : h' (v : D1) = 0 := (h1' _).2 ⟨w, hw⟩
  let z := ((R0).split s0).symm b
  have hz : ((R0).split s0) z = b := ((R0).split s0).apply_symm_apply b
  have hqz : z.2 = q.rangeRestrict b := (R0).split_symm_snd s0 b
  conv_lhs => rw [← hz]
  change PB0 (v : D1) (f z.1 + s0.val z.2) = _
  rw [map_add, hfAdj, hv, map_zero, LinearMap.zero_apply, mul_zero, zero_add]
  change PB0 (v : D1) (s0.val z.2) = _
  rw [hqz]
  rfl

include hhAdj h1 in
/-- The last primal boundary annihilates the first dual image. -/
theorem imageV_descends (y : E0) (v : V) :
    PA1 y (v : A1) = imageV δ f' q' hf' h0' PA1 t0 (q'.rangeRestrict y) v := by
  obtain ⟨x, hx⟩ := v.property
  have hv : h (v : A1) = 0 := (h1 _).2 ⟨x, hx⟩
  let z := ((T0).split t0).symm y
  have hz : ((T0).split t0) z = y := ((T0).split t0).apply_symm_apply y
  have hqz : z.2 = q'.rangeRestrict y := (T0).split_symm_snd t0 y
  conv_lhs => rw [← hz]
  change PA1 (f' z.1 + t0.val z.2) (v : A1) = _
  rw [map_add, LinearMap.add_apply, hhAdj, hv, map_zero, mul_zero, zero_add]
  change PA1 (t0.val z.2) (v : A1) = _
  rw [hqz]
  rfl

include hqAdj in
/-- First square for the paired MIDDLE rows, with its exact connecting sign. -/
theorem middle_first (w : W) (u : U) :
    PQ w (u : Q) = (-1 : ℂ)^εQ *
      imageU f q hf h0 δ' PB0 s0 (δ'.rangeRestrict w) u := by
  have hs : q (s0.val u) = (u : Q) := congrArg Subtype.val (LinearMap.congr_fun s0.property u)
  rw [← hs, hqAdj]
  rfl

include hδAdj in
/-- Second middle square. A choice of dual lift is harmless by the actual
first/last arrow equation, not by a supplied image pairing compatibility. -/
theorem middle_second (u : U') (x : Q) :
    PQ (u : W) x = (-1 : ℂ)^εδ *
      imageV δ f' q' hf' h0' PA1 t0 u (δ.rangeRestrict x) := by
  have ht : q' (t0.val u) = (u : W) := congrArg Subtype.val (LinearMap.congr_fun t0.property u)
  rw [← ht, hδAdj]
  rfl

include hfAdj in
/-- These are exactly the two outer original arrow equations. Their other
squares are imageU_descends and imageV_descends above. -/
theorem first_first (y : D1) (x : A0) :
    PB0 y ((R0).i x) = (-1 : ℂ)^ε0 * PA0 ((T1).q y) x := hfAdj y x

include hhAdj in
theorem last_second (y : D0) (x : A1) :
    PA1 ((T0).i y) x = (-1 : ℂ)^ε1 * PB1 y ((R1).q x) := hhAdj y x

end ArithCoh.Faltings.RiemannRochConstruction.OriginalAdjunctionImagePairings
