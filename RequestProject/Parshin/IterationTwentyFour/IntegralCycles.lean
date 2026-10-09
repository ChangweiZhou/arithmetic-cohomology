import RequestProject.Parshin.IterationTwentyFour.MaximalModels

/-! Actual oriented node incidence and integral cycle reconstruction for the
five explicit four-vertex graphs. Every conserved integer flow has unique
integer coordinates in the displayed fundamental cycles. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators Matrix
namespace ArithCoh.Parshin.IterationTwentyFour

def graphSource (k : Fin 5) : Fin 6 → Fin 4 :=
  match k.val with
  | 0 => ![0, 0, 0, 1, 2, 2]
  | 1 => ![0, 0, 1, 1, 2, 3]
  | 2 => ![0, 0, 1, 1, 2, 2]
  | 3 => ![0, 0, 0, 1, 1, 2]
  | _ => ![0, 0, 1, 1, 2, 3]


def graphTarget (k : Fin 5) : Fin 6 → Fin 4 :=
  match k.val with
  | 0 => ![1, 1, 2, 3, 3, 3]
  | 1 => ![0, 1, 2, 2, 3, 3]
  | 2 => ![0, 1, 2, 3, 3, 3]
  | 3 => ![1, 2, 3, 2, 3, 3]
  | _ => ![0, 1, 2, 3, 2, 3]


def integerCycles (k : Fin 5) : Matrix (Fin 3) (Fin 6) ℤ :=
  match k.val with
  | 0 => ![![-1, 1, 0, 0, 0, 0], ![-1, 0, 1, -1, 1, 0], ![-1, 0, 1, -1, 0, 1]]
  | 1 => ![![1, 0, 0, 0, 0, 0], ![0, 0, -1, 1, 0, 0], ![0, 0, 0, 0, 0, 1]]
  | 2 => ![![1, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 1, 0], ![0, 0, 1, -1, 0, 1]]
  | 3 => ![![1, -1, 0, 1, 0, 0], ![1, 0, -1, 0, 1, 0], ![0, 1, -1, 0, 0, 1]]
  | _ => ![![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]


def cycleChords (k : Fin 5) : Fin 3 → Fin 6 :=
  match k.val with
  | 0 => ![1, 4, 5]
  | 1 => ![0, 3, 5]
  | 2 => ![0, 4, 5]
  | 3 => ![3, 4, 5]
  | _ => ![0, 4, 5]


def nodeConservation (k : Fin 5) (f : Fin 6 → ℤ) (v : Fin 4) : ℤ :=
  ∑ e, ((if graphTarget k e=v then f e else 0) - (if graphSource k e=v then f e else 0))

def cycleFlow (k : Fin 5) (a : Fin 3 → ℤ) (e : Fin 6) : ℤ :=
  ∑ i, a i * integerCycles k i e

theorem cycleFlow_conserved (k : Fin 5) (a : Fin 3 → ℤ) (v : Fin 4) :
    nodeConservation k (cycleFlow k a) v = 0 := by
  fin_cases k <;> fin_cases v <;>
    simp [nodeConservation,cycleFlow,integerCycles,graphSource,graphTarget,Fin.sum_univ_succ] <;> ring

theorem cycleFlow_chords (k : Fin 5) (a : Fin 3 → ℤ) (i : Fin 3) :
    cycleFlow k a (cycleChords k i) = a i := by
  fin_cases k <;> fin_cases i <;>
    simp [cycleFlow,integerCycles,cycleChords,Fin.sum_univ_succ]

/-- Integral surjectivity is produced from the actual four node equations. -/
theorem conserved_flow_reconstruction (k : Fin 5) (f : Fin 6 → ℤ)
    (h : ∀ v, nodeConservation k f v=0) (e : Fin 6) :
    cycleFlow k (fun i => f (cycleChords k i)) e = f e := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  fin_cases k <;> fin_cases e <;>
    simp [nodeConservation,cycleFlow,integerCycles,cycleChords,graphSource,graphTarget,
      Fin.sum_univ_succ] at h0 h1 h2 h3 ⊢ <;> omega

theorem cycleFlow_injective (k : Fin 5) : Function.Injective (cycleFlow k) := by
  intro a b h
  funext i
  have he := congrFun h (cycleChords k i)
  simpa only [cycleFlow_chords] using he

/-- A genuine integral cycle-coordinate equivalence, not a chosen basis input. -/
def integralCycleEquiv (k : Fin 5) :
    (Fin 3 → ℤ) ≃ {f : Fin 6 → ℤ // ∀ v, nodeConservation k f v=0} where
  toFun a := ⟨cycleFlow k a,cycleFlow_conserved k a⟩
  invFun f := fun i => f.val (cycleChords k i)
  left_inv a := by funext i; exact cycleFlow_chords k a i
  right_inv f := by
    apply Subtype.ext
    funext e
    exact conserved_flow_reconstruction k f.val f.property e

theorem integerCycles1_real :
    (integerCycles 0).map (Int.castRingHom ℝ) = cycles1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [integerCycles,cycles1]

theorem integerCycles2_real :
    (integerCycles 1).map (Int.castRingHom ℝ) = cycles2 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [integerCycles,cycles2]

theorem integerCycles3_real :
    (integerCycles 2).map (Int.castRingHom ℝ) = cycles3 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [integerCycles,cycles3]

theorem integerCycles4_real :
    (integerCycles 3).map (Int.castRingHom ℝ) = cycles4 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [integerCycles,cycles4]

theorem integerCycles5_real :
    (integerCycles 4).map (Int.castRingHom ℝ) = cycles5 := by
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [integerCycles,cycles5]

end ArithCoh.Parshin.IterationTwentyFour
