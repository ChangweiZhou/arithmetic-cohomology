module

public import RequestProject.Theta.Support.ThetaModularMarking

/-!
# Marking independence of `‖θ‖` on `Pic_{g−1}`: assembly from the analytic core

The analytic input is **`ThetaNormLatticeIsometry ι`**: if `L` is an invertible complex matrix
mapping the period lattice `ℤ^ι + Ωℤ^ι` onto `ℤ^ι + Ω'ℤ^ι` and carrying the Hermitian form of
`Ω` to that of `Ω'` (`Im Ω' = L (Im Ω) Lᴴ`), then `‖θ‖_{Ω'}(Lz) = ‖θ‖_Ω(z + s)` for a fixed
shift `s`. (This is the `Sp(2g, ℤ)` transformation law of `|θ|`, up to the characteristic shift,
in a form that never names the symplectic matrix.)

From it, for two non-degenerate chain markings `m, m'` of the same surface:

* **`RiemannClassical.change_marking`**: the classical inputs transfer from `m` to `m'`;
* **`thetaNormPic_change_marking`**: `thetaNormPic h' P Q = thetaNormPic h P Q`.

Both take `hT : ThetaNormLatticeIsometry κ` as an explicit hypothesis here; the unconditional
versions are in `ThetaModularMain.lean`.
-/

@[expose] public noncomputable section

open Set Complex Matrix

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface

universe u w

/-- **The analytic core** (transformation law of `‖θ‖` under an isomorphism of principally
polarised complex tori): `L` invertible (inverse `L'`), mapping the period lattice of `Ω` onto that
of `Ω'`, with `Im Ω' = L (Im Ω) Lᴴ`, satisfies `‖θ‖_{Ω'}(Lz) = ‖θ‖_Ω(z + s)` for some `s`. -/
def ThetaNormLatticeIsometry (ι : Type*) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ Ω Ω' L L' : Matrix ι ι ℂ, IsSiegel Ω → IsSiegel Ω' → L * L' = 1 → L' * L = 1 →
    (∀ v ∈ periodLattice Ω, L *ᵥ v ∈ periodLattice Ω') →
    (∀ v ∈ periodLattice Ω', L' *ᵥ v ∈ periodLattice Ω) →
    (imMat Ω').map ((↑) : ℝ → ℂ) = L * (imMat Ω).map ((↑) : ℝ → ℂ) * Lᴴ →
    ∃ s : ι → ℂ, ∀ z, thetaNorm Ω' (L *ᵥ z) = thetaNorm Ω (z + s)

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M]

namespace NondegChainMarking

/-- The shift of the analytic core, for a change of marking. -/
theorem exists_thetaNorm_change (hT : ThetaNormLatticeIsometry κ)
    (m m' : NondegChainMarking S κ) :
    ∃ s : κ → ℂ, ∀ z, thetaNorm m'.periodMatrix (changeMat m m' *ᵥ z) =
      thetaNorm m.periodMatrix (z + s) :=
  hT _ _ _ (changeMat m' m) m.isSiegel m'.isSiegel (changeMat_mul m' m) (changeMat_mul m m')
    (mulVec_mem_periodLattice_change m m') (mulVec_mem_periodLattice_change m' m)
    (imMat_change m m')

/-- On the Jacobians: `‖θ‖_{m'}(ψ x) = ‖θ‖_m(x + [s])`. -/
theorem exists_thetaNormJac_change (hT : ThetaNormLatticeIsometry κ)
    (m m' : NondegChainMarking S κ) :
    ∃ t : Jac m.periodMatrix, ∀ x,
      (letI : Fact (IsSiegel m'.periodMatrix) := ⟨m'.isSiegel⟩
       thetaNormJac m'.periodMatrix (changeJac m m' x)) =
      (letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
       thetaNormJac m.periodMatrix (x + t)) := by
  obtain ⟨s, hs⟩ := exists_thetaNorm_change hT m m'
  refine ⟨Jac.mk _ s, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := Jac.mk_surjective _ x
  rw [changeJac_mk, ← map_add, thetaNormJac_mk, thetaNormJac_mk, hs]

/-- `e' ∈ Θ_{m'}` iff `ψ⁻¹ e' + t ∈ Θ_m`. -/
theorem mem_thetaDivisor_change (m m' : NondegChainMarking S κ) (t : Jac m.periodMatrix)
    (ht : ∀ x,
      (letI : Fact (IsSiegel m'.periodMatrix) := ⟨m'.isSiegel⟩
       thetaNormJac m'.periodMatrix (changeJac m m' x)) =
      (letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
       thetaNormJac m.periodMatrix (x + t))) (e' : Jac m'.periodMatrix) :
    e' ∈ thetaDivisor m'.periodMatrix ↔ changeJac m' m e' + t ∈ thetaDivisor m.periodMatrix := by
  letI : Fact (IsSiegel m'.periodMatrix) := ⟨m'.isSiegel⟩
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  rw [← thetaNormJac_eq_zero_iff, ← thetaNormJac_eq_zero_iff, ← ht,
    changeJac_changeJac m' m e']

variable [PreconnectedSpace M] {p₀ : M}

/-- The Riemann-theorem characterisation transported along a change of marking. -/
theorem riemann_change (m m' : NondegChainMarking S κ) (t : Jac m.periodMatrix)
    (ht : ∀ e', e' ∈ thetaDivisor m'.periodMatrix ↔
      changeJac m' m e' + t ∈ thetaDivisor m.periodMatrix)
    (c : Jac m.periodMatrix) (hc : ∀ e, e ∈ thetaDivisor m.periodMatrix ↔
      ∃ P : Fin (genus S - 1) → M, e = m.ajSum p₀ P + c) (e' : Jac m'.periodMatrix) :
    e' ∈ thetaDivisor m'.periodMatrix ↔
      ∃ P : Fin (genus S - 1) → M, e' = m'.ajSum p₀ P + changeJac m m' (c - t) := by
  rw [ht, hc]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, ?_⟩
    rw [ajSum_change m m', ← map_add, ← changeJac_changeJac m' m e']
    congr 1
    rw [show changeJac m' m e' = m.ajSum p₀ P + c - t by rw [← hP]; abel]
    abel
  · rintro ⟨P, hP⟩
    refine ⟨P, ?_⟩
    rw [hP, ajSum_change m m', ← map_add, changeJac_changeJac]
    abel

/-- **The classical inputs transfer along a change of marking.** -/
theorem RiemannClassical.change_marking (hT : ThetaNormLatticeIsometry κ)
    {m : NondegChainMarking S κ} (h : RiemannClassical m p₀) (m' : NondegChainMarking S κ) :
    RiemannClassical m' p₀ := by
  obtain ⟨t, ht⟩ := exists_thetaNormJac_change hT m m'
  have hΘ := mem_thetaDivisor_change m m' t ht
  refine ⟨⟨_, riemann_change m m' t hΘ _ (riemannConstant_spec h)⟩, fun t' ht' => ?_,
    fun e' => ?_⟩
  · have hstab : ∀ e, e ∈ thetaDivisor m.periodMatrix ↔
        e + changeJac m' m t' ∈ thetaDivisor m.periodMatrix := by
      intro e
      have h1 := hΘ (changeJac m m' (e - t))
      have h2 := hΘ (changeJac m m' (e - t) + t')
      rw [changeJac_changeJac, sub_add_cancel] at h1
      rw [map_add, changeJac_changeJac, sub_add_eq_add_sub, sub_add_cancel] at h2
      rw [← h1, ht', h2]
    have h0 := h.theta_stabilizer _ hstab
    rw [← changeJac_changeJac m' m t', h0, map_zero]
  · obtain ⟨P, hP⟩ := h.jacobi_inversion (changeJac m' m e')
    exact ⟨P, by rw [ajSum_change m m', hP, changeJac_changeJac]⟩

/-- **Marking independence of `‖θ‖` on `Pic_{g−1}`**, from the analytic core: for two
non-degenerate chain markings `m, m'` of the same surface, with the classical inputs for each,
`‖θ‖(P₁ + … + P_g − Q)` computed with `m'` equals the one computed with `m`. -/
theorem thetaNormPic_change_marking_of (hT : ThetaNormLatticeIsometry κ)
    {m m' : NondegChainMarking S κ} (h : RiemannClassical m p₀) (h' : RiemannClassical m' p₀)
    (P : Fin (genus S) → M) (Q : M) : thetaNormPic h' P Q = thetaNormPic h P Q := by
  obtain ⟨t, ht⟩ := exists_thetaNormJac_change hT m m'
  have hΘ := mem_thetaDivisor_change m m' t ht
  have hκ : changeJac m m' (riemannConstant h - t) = riemannConstant h' :=
    riemannConstant_unique h' (riemann_change m m' t hΘ _ (riemannConstant_spec h))
  have hpic : picToJac h' P Q = changeJac m m' (picToJac h P Q - t) := by
    simp only [picToJac, ← hκ, ajSum_change m m', abelJacobi_change m m', map_sub, map_add]
    abel
  unfold thetaNormPic
  rw [hpic, ht, sub_add_cancel]

end NondegChainMarking

end ArithCoh.Theta
