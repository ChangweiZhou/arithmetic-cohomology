module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma3

/-!
# Arithmetic Riemann–Roch (Faltings, *Calculus on Arithmetic Surfaces*,
Theorem 3): `χ(ℒ) = ½(ℒ, ℒ − ω_X) + χ(𝒪_X)`

Thin assembly. The paper's proof shows the defect
`χ(D) − (½(D, D−ω) + χ(𝒪))` is invariant under its three moves (Lemma 3)
and vanishes at `0` (Lemma 1). `Reachable` captures "obtained from `0` by
the paper's moves"; the master theorem `arithmetic_riemann_roch` is
conditional on the named reduction principle `hreach` (every Arakelov
divisor is so reachable). The companion module
`ArithmeticRiemannRoch_Reachability.lean` discharges `hreach` from explicit
named geometric inputs (`RRReachabilityInputs`: Theorem 1(iii) section
moves, fibre-component moves, and Theorem 1(ii) infinite moves), yielding
the unconditional `arithmetic_riemann_roch_of_inputs`.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- Divisors reachable from `0` by the paper's moves.

The forward constructors (`add_sect`, `add_fibre`, `add_comp`, `add_inf`)
add a move; the backward constructors (`sub_sect`, `sub_comp`, `sub_inf`)
subtract one. The backward moves are needed because Arakelov divisors
carry arbitrary integer (finite) and real (infinite) coefficients: a
horizontal prime occurring with negative multiplicity, or an archimedean
coefficient `r < 0`, cannot be produced by forward moves alone. (Integer
fibre multiples already take `n : ℤ`, so `add_fibre` covers both signs.)
Defect invariance under the backward moves follows from the forward
invariance (`ArithmeticRiemannRoch_Lemma3`: `defect_invariant_*_inv`). -/
public inductive Reachable (R : RRData D) : D → Prop where
  | zero : Reachable R 0
  | add_sect {d : D} (S : SectionMoveData R) :
      Reachable R d → Reachable R (d + S.sect)
  | sub_sect {d : D} (S : SectionMoveData R) :
      Reachable R d → Reachable R (d - S.sect)
  | add_fibre {d : D} (F : FibreMoveData R) (n : ℤ) :
      Reachable R d → Reachable R (d + n • F.fibre)
  | add_comp {d : D} (C : FibreComponentData R) :
      Reachable R d → Reachable R (d + C.comp)
  | sub_comp {d : D} (C : FibreComponentData R) :
      Reachable R d → Reachable R (d - C.comp)
  | add_inf {d : D} (M : InfFibreMoveData R) (r : ℝ) :
      Reachable R d → Reachable R (d + M.infFibre r)
  | sub_inf {d : D} (M : InfFibreMoveData R) (r : ℝ) :
      Reachable R d → Reachable R (d - M.infFibre r)

/-- The defect vanishes on reachable divisors (induction on the move chain). -/
public theorem defect_reachable (R : RRData D) (d : D)
    (h : Reachable R d) : defect R d = 0 := by
  induction h with
  | zero => exact defect_zero R
  | add_sect S _ ih => rw [defect_invariant_section R S _]; exact ih
  | sub_sect S _ ih => rw [defect_invariant_section_inv R S _]; exact ih
  | add_fibre F n _ ih => rw [defect_invariant_fibre R F _ n]; exact ih
  | add_comp C _ ih => rw [defect_invariant_comp R C _]; exact ih
  | sub_comp C _ ih => rw [defect_invariant_comp_inv R C _]; exact ih
  | add_inf M r _ ih => rw [defect_invariant_inf R M _ r]; exact ih
  | sub_inf M r _ ih => rw [defect_invariant_inf_inv R M _ r]; exact ih

/-- Faltings' Theorem 3 (arithmetic Riemann–Roch), at the divisor level
    `ℒ = 𝒪(D)` to which the paper reduces: assuming every Arakelov divisor
    is reachable from `0` by the paper's moves, `χ(D) = ½(D, D−ω) + χ(𝒪)`. -/
public theorem arithmetic_riemann_roch (R : RRData D)
    (hreach : ∀ d : D, Reachable R d) (d : D) :
    R.chi d = 1 / 2 * R.ipair d (d - R.omega) + R.chiO := by
  have h := defect_reachable R d (hreach d)
  simp only [defect] at h
  linarith

end ArithCoh.Faltings.Calculus
