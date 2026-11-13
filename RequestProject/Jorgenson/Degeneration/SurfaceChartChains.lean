module

public import RequestProject.Jorgenson.Degeneration.SurfacePeriodBounds
public import Mathlib.Topology.Path

/-! # Actual piecewise smooth chart chains and their periods

Each segment is a genuine path in the surface, and consecutive endpoints agree
as surface points. The period is the finite sum of the actual segment integrals.
-/

@[expose] public noncomputable section

open Set Topology

namespace ArithCoh.Jorgenson.Degeneration.Differentials

open ArithCoh.Jorgenson.Surface

universe u
variable {M : Type u} [TopologicalSpace M]

structure ChartChain (S : FiniteHolAtlas M) (n : ℕ) where
  index : Fin (n + 1) → S.ι
  curve : Fin (n + 1) → ℝ → ℂ
  smooth : ∀ k, ContDiff ℝ 1 (curve k)
  mem : ∀ k, MapsTo (curve k) (uIcc (0 : ℝ) 1) (S.chart (index k)).target
  join : ∀ k : Fin n,
    (S.chart (index k.castSucc)).symm (curve k.castSucc 1) =
      (S.chart (index k.succ)).symm (curve k.succ 0)

namespace ChartChain

variable {S : FiniteHolAtlas M} {n : ℕ}

def start (C : ChartChain S n) : M := (S.chart (C.index 0)).symm (C.curve 0 0)

def finish (C : ChartChain S n) : M :=
  (S.chart (C.index (Fin.last n))).symm (C.curve (Fin.last n) 1)

def segmentPath (C : ChartChain S n) (k : Fin (n + 1)) :
    Path ((S.chart (C.index k)).symm (C.curve k 0))
      ((S.chart (C.index k)).symm (C.curve k 1)) where
  toFun t := (S.chart (C.index k)).symm (C.curve k t)
  continuous_toFun := (S.chart (C.index k)).continuousOn_symm.comp_continuous
    ((C.smooth k).continuous.comp continuous_subtype_val)
    (fun t => C.mem k (by simpa only [uIcc_of_le zero_le_one] using t.property))
  source' := rfl
  target' := rfl

/-- Concatenate precisely the initial chart segments, using only the
proved endpoint joins. No arbitrary endpoint-to-endpoint path is chosen. -/
def pathTo (C : ChartChain S n) (k : Fin (n + 1)) :
    Path C.start ((S.chart (C.index k)).symm (C.curve k 1)) :=
  Fin.induction (motive := fun k => Path C.start ((S.chart (C.index k)).symm (C.curve k 1)))
    (C.segmentPath 0)
    (fun i p => p.trans ((C.segmentPath i.succ).cast (C.join i) rfl)) k

def path (C : ChartChain S n) : Path C.start C.finish := C.pathTo (Fin.last n)

theorem path_nonempty (C : ChartChain S n) : Nonempty (Path C.start C.finish) := ⟨C.path⟩

def integral (C : ChartChain S n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω : Differential S E) : E :=
  ∑ k, period ω (C.index k) (C.curve k)

theorem integral_add (C : ChartChain S n) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ω η : Differential S E) : C.integral (ω + η) = C.integral ω + C.integral η := by
  have he (k : Fin (n + 1)) := period_add ω η (C.index k) (C.curve k)
    (period_integrable ω (C.index k) (C.curve k) (C.smooth k) (C.mem k))
    (period_integrable η (C.index k) (C.curve k) (C.smooth k) (C.mem k))
  unfold integral
  simp_rw [he]
  exact Finset.sum_add_distrib

theorem integral_map (C : ChartChain S n)
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) (ω : Differential S E) :
    C.integral (Differentials.map L ω) = L (C.integral ω) := by
  unfold integral
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact period_map L ω (C.index k) (C.curve k)
    (period_integrable ω (C.index k) (C.curve k) (C.smooth k) (C.mem k))

end ChartChain
end ArithCoh.Jorgenson.Degeneration.Differentials
