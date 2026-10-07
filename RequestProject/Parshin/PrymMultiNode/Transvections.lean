import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open scoped BigOperators

namespace ArithCoh.Parshin.PrymMultiNode

abbrev Bit := ZMod 2
abbrev Vector (g : ℕ) := Fin g → Bit
abbrev Label (g : ℕ) := Vector g × Vector g

def dot {g : ℕ} (x y : Vector g) : Bit := ∑ i, x i * y i

def transvection {g : ℕ} (v : Vector g) (x : Label g) : Label g :=
  (fun j => x.1 j + dot x.2 v * v j, x.2)

@[simp] theorem transvection_second {g : ℕ} (v : Vector g) (x : Label g) :
    (transvection v x).2 = x.2 := rfl

theorem transvection_involutive {g : ℕ} (v : Vector g) :
    Function.Involutive (transvection v) := by
  intro x
  apply Prod.ext
  · funext j
    change (x.1 j + dot x.2 v * v j) + dot x.2 v * v j = x.1 j
    have h : (2 : Bit) = 0 := by decide
    linear_combination (dot x.2 v * v j) * h
  · rfl

theorem transvections_commute {g : ℕ} (v w : Vector g) :
    Function.Commute (transvection v) (transvection w) := by
  intro x
  apply Prod.ext
  · funext j
    dsimp [transvection]
    ring
  · rfl

@[simp] theorem transvection_zero {g : ℕ} (v : Vector g) :
    transvection v 0 = 0 := by
  apply Prod.ext
  · funext j; simp [transvection, dot]
  · rfl

theorem transvection_preserves_nonzero {g : ℕ} (v : Vector g) (x : Label g)
    (hx : x ≠ 0) : transvection v x ≠ 0 := by
  intro h
  have hh := congrArg (transvection v) h
  exact hx (by simpa only [transvection_involutive v x, transvection_zero] using hh)

/-- Simultaneous action of a possibly dependent list of vanishing cycles.
No linear-independence condition is imposed on the list. -/
def ghostAction {g k : ℕ} (v : Fin k → Vector g) (a : Vector k)
    (x : Label g) : Label g :=
  (fun j => x.1 j + ∑ i, a i * dot x.2 (v i) * v i j, x.2)

@[simp] theorem ghostAction_zero {g k : ℕ} (v : Fin k → Vector g) (x : Label g) :
    ghostAction v 0 x = x := by
  apply Prod.ext
  · funext j; simp [ghostAction]
  · rfl

theorem ghostAction_add {g k : ℕ} (v : Fin k → Vector g)
    (a b : Vector k) (x : Label g) :
    ghostAction v (a + b) x = ghostAction v a (ghostAction v b x) := by
  apply Prod.ext
  · funext j
    simp only [ghostAction, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · rfl

theorem ghostAction_involutive {g k : ℕ} (v : Fin k → Vector g) (a : Vector k) :
    Function.Involutive (ghostAction v a) := by
  intro x
  rw [← ghostAction_add]
  have ha : a + a = 0 := by
    funext i
    have h : (2 : Bit) = 0 := by decide
    change a i + a i = 0
    linear_combination (a i) * h
  rw [ha, ghostAction_zero]

theorem ghostAction_preserves_nonzero {g k : ℕ} (v : Fin k → Vector g)
    (a : Vector k) (x : Label g) (hx : x ≠ 0) : ghostAction v a x ≠ 0 := by
  intro h
  have hz : ghostAction v a 0 = 0 := by
    apply Prod.ext
    · funext j; simp [ghostAction, dot]
    · rfl
  have hh := congrArg (ghostAction v a) h
  exact hx (by simpa only [ghostAction_involutive v a x, hz] using hh)

theorem ghostAction_generator {g k : ℕ} (v : Fin k → Vector g) (i : Fin k)
    (x : Label g) :
    ghostAction v (Pi.single i 1) x = transvection (v i) x := by
  apply Prod.ext
  · funext j
    simp [ghostAction, transvection, Pi.single_apply]
  · rfl

def nonzeroLabels (g : ℕ) : Finset (Label g) := Finset.univ.filter (· ≠ 0)

def orbit {g k : ℕ} (v : Fin k → Vector g) (x : Label g) : Finset (Label g) :=
  Finset.univ.image (fun a : Vector k => ghostAction v a x)

theorem self_mem_orbit {g k : ℕ} (v : Fin k → Vector g) (x : Label g) :
    x ∈ orbit v x := by
  exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ghostAction_zero v x⟩

theorem orbit_nonzero {g k : ℕ} (v : Fin k → Vector g) (x : Label g) (hx : x ≠ 0) :
    orbit v x ⊆ nonzeroLabels g := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ghostAction_preserves_nonzero v a x hx⟩

theorem orbit_action {g k : ℕ} (v : Fin k → Vector g) (a : Vector k) (x : Label g) :
    orbit v (ghostAction v a x) = orbit v x := by
  ext y
  constructor <;> intro hy
  · rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    exact Finset.mem_image.mpr ⟨b + a, Finset.mem_univ _, ghostAction_add v b a x⟩
  · rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    refine Finset.mem_image.mpr ⟨b + a, Finset.mem_univ _, ?_⟩
    rw [ghostAction_add, ghostAction_involutive]

def orbitPartition {g k : ℕ} (v : Fin k → Vector g) : Finset (Finset (Label g)) :=
  (nonzeroLabels g).image (orbit v)

def fixedCount {g k : ℕ} (v : Fin k → Vector g) (a : Vector k) : ℕ :=
  ((nonzeroLabels g).filter (fun x => ghostAction v a x = x)).card

/-- The integer-valued character used in the finite Fourier trace.
This is a character-trace calculation, not an assumed eigenspace dimension. -/
def character {k : ℕ} (e a : Vector k) : ℤ := if dot e a = 0 then 1 else -1

def characterTraceNumerator {g k : ℕ} (v : Fin k → Vector g) (e : Vector k) : ℤ :=
  3 * ∑ a : Vector k, character e a * (fixedCount v a : ℤ)

def characterTraceMultiplicity {g k : ℕ} (v : Fin k → Vector g) (e : Vector k) : ℤ :=
  characterTraceNumerator v e / (2 ^ k)

end ArithCoh.Parshin.PrymMultiNode
