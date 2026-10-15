module

public import RequestProject.Faltings.Degenerating.Jacobians_Defs

/-!
# §3 graph lemmas (1 of 3): the differential

`d` on generators; the augmentation vanishes on `im d`
(each edge contributes `+1 − 1 = 0`).
-/

/-- `d` on a generator. -/
public theorem DualGraph.boundary_single (Γ : DualGraph) (e : Γ.E) :
    Γ.boundary (Finsupp.single e (1 : ℤ))
      = Finsupp.single (Γ.start e) (1 : ℤ) - Finsupp.single (Γ.finish e) 1 := by
  simp only [DualGraph.boundary]
  rw [Finsupp.linearCombination_single, one_smul]

/-- Augmentation: sum of coefficients. -/
@[expose] public noncomputable def DualGraph.aug (Γ : DualGraph) : (Γ.V →₀ ℤ) →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => (1 : ℤ)

public theorem DualGraph.aug_single (Γ : DualGraph) (v : Γ.V) :
    Γ.aug (Finsupp.single v (1 : ℤ)) = 1 := by
  simp only [DualGraph.aug]
  rw [Finsupp.linearCombination_single, one_smul]

/-- `aug` vanishes on a single boundary generator. -/
public theorem DualGraph.aug_boundary_single (Γ : DualGraph) (a : Γ.E) (b : ℤ) :
    Γ.aug (Γ.boundary (Finsupp.single a b)) = 0 := by
  have h0 : Γ.aug (Finsupp.single (Γ.start a) (1 : ℤ)
      - Finsupp.single (Γ.finish a) 1) = 0 := by
    rw [map_sub, DualGraph.aug_single, DualGraph.aug_single, sub_self]
  have h1 : Γ.boundary (Finsupp.single a b)
      = b • (Finsupp.single (Γ.start a) (1 : ℤ)
        - Finsupp.single (Γ.finish a) 1) := by
    simp only [DualGraph.boundary]
    rw [Finsupp.linearCombination_single]
  rw [h1, map_smul, smul_eq_mul, h0, mul_zero]

/-- The coefficient sum of `d(c)` is zero: boundaries have total degree 0. -/
public theorem DualGraph.boundary_coeffSum (Γ : DualGraph) (c : Γ.E →₀ ℤ) :
    Γ.aug (Γ.boundary c) = 0 := by
  induction c using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, DualGraph.aug_boundary_single, ih, add_zero]
