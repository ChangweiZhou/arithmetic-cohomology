module

public import RequestProject.Theta.Analytic.Jacobian
public import RequestProject.Theta.Analytic.QuasiPeriodic
public import RequestProject.Theta.Analytic.Holomorphic
public import RequestProject.Theta.Analytic.Nonvanishing

/-!
# The theta divisor on the abstract Jacobian (milestone T2, `ThetaDivisor.lean`)

* `riemannTheta_add_periodLattice`: for symmetric `Ω` and `v ∈ ℤ^ι + Ωℤ^ι`,
  `θ(z + v) = c · θ(z)` with `c ≠ 0` (the automorphy factor of T1's quasi-periodicity);
* `thetaDivisor Ω ⊆ Jac Ω`: the image of the zero set of `θ(·, Ω)`, well defined by the above
  (`mk_mem_thetaDivisor_iff`, `preimage_thetaDivisor`);
* `thetaDivisor_isClosed`, `thetaDivisor_ne_univ` (from T1's `riemannTheta_ne_zero_somewhere`),
  and `thetaDivisor_neg` (Θ is symmetric, since θ is even).
-/

@[expose] public noncomputable section

open Complex Matrix Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-- Quasi-periodicity under the whole period lattice, with a non-zero automorphy factor. -/
theorem riemannTheta_add_periodLattice {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (z : ι → ℂ)
    {v : ι → ℂ} (hv : v ∈ periodLattice Ω) :
    ∃ c : ℂ, c ≠ 0 ∧ riemannTheta Ω (z + v) = c * riemannTheta Ω z := by
  obtain ⟨m, n, rfl⟩ := (mem_periodLattice_iff Ω v).1 hv
  rw [← add_assoc, riemannTheta_add_lattice hΩ z m n]
  exact ⟨_, Complex.exp_ne_zero _, rfl⟩

theorem riemannTheta_add_periodLattice_eq_zero_iff {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm)
    (z : ι → ℂ) {v : ι → ℂ} (hv : v ∈ periodLattice Ω) :
    riemannTheta Ω (z + v) = 0 ↔ riemannTheta Ω z = 0 := by
  obtain ⟨c, hc, he⟩ := riemannTheta_add_periodLattice hΩ z hv
  rw [he, mul_eq_zero, or_iff_right hc]

/-- The theta divisor `Θ ⊆ Jac Ω`: the image of the zero set of `θ(·, Ω)`. -/
def thetaDivisor (Ω : Matrix ι ι ℂ) : Set (Jac Ω) :=
  Jac.mk Ω '' {z | riemannTheta Ω z = 0}

/-- `Θ` is well defined: membership of `[z]` depends only on whether `θ(z) = 0`. -/
theorem mk_mem_thetaDivisor_iff {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (z : ι → ℂ) :
    Jac.mk Ω z ∈ thetaDivisor Ω ↔ riemannTheta Ω z = 0 := by
  constructor
  · rintro ⟨w, hw, he⟩
    have hmem : z - w ∈ periodLattice Ω := (Jac.mk_eq_mk_iff Ω z w).1 he.symm
    have : z = w + (z - w) := by abel
    rw [this, riemannTheta_add_periodLattice_eq_zero_iff hΩ w hmem]
    exact hw
  · intro h
    exact ⟨z, h, rfl⟩

theorem preimage_thetaDivisor {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) :
    Jac.mk Ω ⁻¹' thetaDivisor Ω = {z | riemannTheta Ω z = 0} := by
  ext z
  exact mk_mem_thetaDivisor_iff hΩ z

/-- `Θ` is closed in `Jac Ω`. -/
theorem thetaDivisor_isClosed {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) :
    IsClosed (thetaDivisor Ω) := by
  rw [← (Jac.isQuotientMap_mk Ω).isClosed_preimage, preimage_thetaDivisor hΩ.1]
  exact isClosed_eq (riemannTheta_continuous hΩ.2) continuous_const

/-- `Θ ≠ Jac Ω` (θ is not identically zero). -/
theorem thetaDivisor_ne_univ {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) :
    thetaDivisor Ω ≠ univ := by
  intro h
  obtain ⟨z, hz⟩ := riemannTheta_ne_zero_somewhere hΩ.2
  have hmem : Jac.mk Ω z ∈ thetaDivisor Ω := h ▸ mem_univ _
  exact hz ((mk_mem_thetaDivisor_iff hΩ.1 z).1 hmem)

/-- The complement of `Θ` is open and non-empty. -/
theorem thetaDivisor_compl_nonempty {Ω : Matrix ι ι ℂ} (hΩ : IsSiegel Ω) :
    (thetaDivisor Ω)ᶜ.Nonempty :=
  nonempty_compl.2 (thetaDivisor_ne_univ hΩ)

/-- `Θ` is symmetric: `-Θ = Θ` (θ is even). -/
theorem thetaDivisor_neg {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (x : Jac Ω) :
    -x ∈ thetaDivisor Ω ↔ x ∈ thetaDivisor Ω := by
  obtain ⟨z, rfl⟩ := Jac.mk_surjective Ω x
  rw [← map_neg, mk_mem_thetaDivisor_iff hΩ, mk_mem_thetaDivisor_iff hΩ, riemannTheta_neg]

end ArithCoh.Theta
