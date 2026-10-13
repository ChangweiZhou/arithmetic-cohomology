module

public import RequestProject.Archimedean.WentworthCircleAbsDAdjointPair
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

set_option autoImplicit false

/-!
# Actual two-sided |D| as a densely defined closed complex Hilbert operator

The original maximal Fourier domain and action were constructed on
genuine probability-Haar complex circle L². This file recasts the
ALREADY PROVED exact Fourier graph in Mathlib's unbounded LinearPMap,
retaining all signed integer frequencies.

No new domain is stipulated. The graph is literally the previously
proved weighted Fourier relation, hence closed; its domain is exactly
the original weighted ℓ² domain and is dense by the genuine two-sided
Fourier basis. This is not the geometric compact-exterior DtN.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped Topology InnerProductSpace ENNReal

/-- The maximal Fourier multiplier graph is a complex submodule. -/
def absDGraphSubmodule : Submodule ℂ (H × H) where
  carrier := absDGraph
  zero_mem' := by
    change ∀ n : ℤ, coeff (0 : H) n =
      (frequency n : ℂ) * coeff (0 : H) n
    intro n
    simp only [coeff_zero, mul_zero]
  add_mem' := by
    intro p q hp hq
    change ∀ n : ℤ, coeff p.2 n =
      (frequency n : ℂ) * coeff p.1 n at hp
    change ∀ n : ℤ, coeff q.2 n =
      (frequency n : ℂ) * coeff q.1 n at hq
    change ∀ n : ℤ, coeff (p.2 + q.2) n =
      (frequency n : ℂ) * coeff (p.1 + q.1) n
    intro n
    rw [coeff_add, coeff_add, hp n, hq n, mul_add]
  smul_mem' := by
    intro a p hp
    change ∀ n : ℤ, coeff p.2 n =
      (frequency n : ℂ) * coeff p.1 n at hp
    change ∀ n : ℤ, coeff (a • p.2) n =
      (frequency n : ℂ) * coeff (a • p.1) n
    intro n
    rw [coeff_smul, coeff_smul, hp n]
    ring

/-- No nonzero vertical element occurs in the exact Fourier graph. -/
theorem absDGraphSubmodule_vertical_zero
    (p : H × H) (hp : p ∈ absDGraphSubmodule)
    (h0 : p.1 = 0) : p.2 = 0 := by
  apply coeff_ext
  intro n
  change coeff p.2 n = coeff (0 : H) n
  change ∀ m : ℤ, coeff p.2 m =
    (frequency m : ℂ) * coeff p.1 m at hp
  rw [hp n, h0, coeff_zero, mul_zero]

/-- The genuine maximal two-sided Haar |D| as a partial operator. -/
def absDPartial : H →ₗ.[ℂ] H :=
  absDGraphSubmodule.toLinearPMap

/-- Exact graph identification for the genuine Fourier |D|. -/
theorem absDPartial_graph_eq :
    absDPartial.graph = absDGraphSubmodule := by
  exact Submodule.toLinearPMap_graph_eq absDGraphSubmodule
    absDGraphSubmodule_vertical_zero

/-- Its domain is precisely the original maximal weighted Fourier domain. -/
theorem absDPartial_domain_eq :
    absDPartial.domain = absDDomain := by
  rw [absDPartial, Submodule.toLinearPMap_domain]
  ext f
  simp only [Submodule.mem_map, LinearMap.fst_apply]
  constructor
  · rintro ⟨p, hp, hfst⟩
    change p ∈ absDGraph at hp
    obtain ⟨u, hu⟩ := (absDGraph_iff p).mp hp
    have hf : f = u.val := by
      calc
        f = p.1 := hfst.symm
        _ = u.val := congrArg Prod.fst hu
    rw [hf]
    exact u.property
  · intro hf
    refine ⟨(f, absD ⟨f, hf⟩), ?_, rfl⟩
    change (f, absD ⟨f, hf⟩) ∈ absDGraph
    exact (absDGraph_iff _).mpr ⟨⟨f, hf⟩, rfl⟩

/-- Its action is exactly the original true Fourier multiplier. -/
theorem absDPartial_apply (f : absDDomain) :
    absDPartial ⟨f.val, by
      rw [absDPartial_domain_eq]
      exact f.property⟩ = absD f := by
  have hp : (f.val, absD f) ∈ absDPartial.graph := by
    rw [absDPartial_graph_eq]
    change (f.val, absD f) ∈ absDGraph
    exact (absDGraph_iff _).mpr ⟨f, rfl⟩
  have hf : f.val ∈ absDPartial.domain := by
    rw [absDPartial_domain_eq]
    exact f.property
  exact ((LinearPMap.image_iff hf).mpr hp).symm

/-- Density in the true complex Haar-L² space from signed Fourier modes. -/
theorem absDPartial_denseDomain :
    Dense (absDPartial.domain : Set H) := by
  rw [absDPartial_domain_eq]
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr
    absDDomain_dense

/-- Closed graph on the maximal weighted Fourier domain. -/
theorem absDPartial_isClosed : absDPartial.IsClosed := by
  change IsClosed (absDPartial.graph : Set (H × H))
  rw [absDPartial_graph_eq]
  exact absDGraph_closed

end ArithCoh.Archimedean.WentworthCircle
end
