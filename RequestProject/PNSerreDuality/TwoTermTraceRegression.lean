module

public import RequestProject.PNSerreDuality.LaurentTotalWindow
public import RequestProject.PNSerreDuality.TwistHomLaurent
public import RequestProject.PNSerreDuality.TwistCechLaurentEquiv
public import RequestProject.PNSerreDuality.TwistTraceNaturality
public import RequestProject.PNSerreDuality.S3BTwoTermCech

/-! Two-column trace comparisons for actual morphisms of twists. The columns are
in degrees -1 and 0, so their Laurent total uses the usual mapping-cone signs. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

/-- The literal two-column polynomial complex `[O(a) --sigma--> O(b)]`,
with its source in degree -1 and target in degree 0. -/
def twoTermPolyData (a b : ℤ) (σ : L (Fin (N + 1)) R)
    (hσ : ∀ α ∈ σ.support, (∀ i, 0 ≤ α i) ∧ ∑ i, α i = b - a) : PolyData R N where
  deg j := if j = -1 then a else b
  rank j := if j = -1 ∨ j = 0 then 1 else 0
  mat j _ _ := if j = 0 then σ else 0
  mat_poly j l l' α hα := by
    by_cases hj : j = 0
    · subst j
      simpa using hσ α (by simpa using hα)
    · simp [hj] at hα
  mat_mul j l l'' _ _ := by
    apply sum_eq_zero
    intro l' _
    by_cases hj : j = 0
    · subst j
      simp
    · simp [hj]

/-- Extract the polynomial from the actual sheaf morphism, without supplying a
replacement differential or assuming that the twists lie in a vanishing range. -/
def twistHomTwoTermData {a b : ℤ} (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    PolyData R N :=
  twoTermPolyData a b (chartSigma f 0) (twistHom_poly f hN)

@[simp] lemma twistHomTwoTermData_deg_source {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    (twistHomTwoTermData f hN).deg (-1) = a := by
  simp [twistHomTwoTermData, twoTermPolyData]

@[simp] lemma twistHomTwoTermData_deg_target {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    (twistHomTwoTermData f hN).deg 0 = b := by
  simp [twistHomTwoTermData, twoTermPolyData]

@[simp] lemma twistHomTwoTermData_mat {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    (twistHomTwoTermData f hN).mat 0 0 0 = chartSigma f 0 := rfl

/-- Identification of the horizontal differential with the actual sheaf map,
on every Cech cochain, including all twists. -/
theorem twistHomTwoTermData_actual_map {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N)
    (c : (pnS R N a).Cochain) :
    ΛC b (mapCochain ((SheafOfModules.toSheaf _).map f) (pnSys R N) c) =
      mulCochain ((twistHomTwoTermData f hN).mat 0 0 0) (ΛC a c) :=
  ΛC_twistHom f c

def twistHomTwoTermTotal {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    CochainComplex (ModuleCat R) ℤ :=
  (totT R N (twistHomTwoTermData f hN) (allSlots (twistHomTwoTermData f hN))
    (allSlots_ok (twistHomTwoTermData f hN))).complex

def twistHomTwoTermDualTotal {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    CochainComplex (ModuleCat R) ℤ :=
  (totG R N (twistHomTwoTermData f hN) (allSlots (twistHomTwoTermData f hN))
    (allSlots_ok (twistHomTwoTermData f hN))).complex

/-- The actual cochain trace comparison of the two-column total, with its
horizontal differential retained. -/
def twistHomTwoTermTraceMap {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    twistHomTwoTermDualTotal f hN ⟶ dualCx (twistHomTwoTermTotal f hN) N :=
  localTotTraceMap R N (twistHomTwoTermData f hN)
    (allSlots (twistHomTwoTermData f hN)) (allSlots_ok (twistHomTwoTermData f hN))

theorem twistHomTwoTermTraceMap_quasiIso {a b : ℤ}
    (f : PNTwist R N a ⟶ PNTwist R N b) (hN : 0 < N) :
    QuasiIso (twistHomTwoTermTraceMap f hN) :=
  localTotTraceMap_quasiIso (twistHomTwoTermData f hN) hN

variable (R) in
/-- The actual multiplication morphism X0 : O(-3) → O(-2) on P1. -/
def p1X0TwistMap : PNTwist R 1 (-3) ⟶ PNTwist R 1 (-2) :=
  globalSectionMul R 1 (show (1 : ℤ) + (-3) = -2 by decide)
    (H0AddEquiv (modAb (PNTwist R 1 1)) ⊤ (p1X0Class R))

variable (R) in
theorem p1X0TwoTermTraceMap_quasiIso :
    QuasiIso (twistHomTwoTermTraceMap (p1X0TwistMap R) (by decide)) :=
  twistHomTwoTermTraceMap_quasiIso _ _

end ArithCoh.PNSerre
