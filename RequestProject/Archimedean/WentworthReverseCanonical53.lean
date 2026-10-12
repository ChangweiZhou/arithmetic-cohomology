module

public import RequestProject.Archimedean.WentworthReverseNormal58
public import Mathlib.Topology.Algebra.Monoid

set_option autoImplicit false

/-!
# W08 (4.1), (4.24) -> pointwise canonical-density limit (5.3)

The Arakelov density is the finite Hermitian expression
  (1 / g) sum_{i,j} (Im Ω)⁻¹ᵢⱼ Re(ωᵢ conjugate(ωⱼ)).
The surviving component contributes g_here/g by comparing the genus-g
and genus-g_here normalizations.  The opposite-component differential
coefficients tend to zero; its inverse-period block need NOT tend to zero.

This does not construct the plumbing family, holomorphic period basis,
or inverse period matrices. It proves their numerical-density consequence.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

open Filter

def realHermitianBlock {m n : ℕ}
    (H : Fin m → Fin n → ℝ)
    (u : Fin m → ℂ) (v : Fin n → ℂ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n,
    H i j * ((u i).re * (v j).re + (u i).im * (v j).im)

/-- Entrywise limits of real period-matrix and complex differential
coefficients pass through the actual finite Hermitian double sum. -/
theorem realHermitianBlock_tendsto
    {α : Type*} (F : Filter α) {m n : ℕ}
    (H : α → Fin m → Fin n → ℝ)
    (u : α → Fin m → ℂ) (v : α → Fin n → ℂ)
    (H0 : Fin m → Fin n → ℝ)
    (u0 : Fin m → ℂ) (v0 : Fin n → ℂ)
    (hH : ∀ i j, Tendsto (fun t => H t i j) F (nhds (H0 i j)))
    (hu : ∀ i, Tendsto (fun t => u t i) F (nhds (u0 i)))
    (hv : ∀ j, Tendsto (fun t => v t j) F (nhds (v0 j))) :
    Tendsto (fun t => realHermitianBlock (H t) (u t) (v t)) F
      (nhds (realHermitianBlock H0 u0 v0)) := by
  unfold realHermitianBlock
  apply tendsto_finsetSum Finset.univ
  intro i _
  apply tendsto_finsetSum Finset.univ
  intro j _
  have hure : Tendsto (fun t => (u t i).re) F (nhds (u0 i).re) :=
    (Complex.continuous_re.tendsto (u0 i)).comp (hu i)
  have huim : Tendsto (fun t => (u t i).im) F (nhds (u0 i).im) :=
    (Complex.continuous_im.tendsto (u0 i)).comp (hu i)
  have hvre : Tendsto (fun t => (v t j).re) F (nhds (v0 j).re) :=
    (Complex.continuous_re.tendsto (v0 j)).comp (hv j)
  have hvim : Tendsto (fun t => (v t j).im) F (nhds (v0 j).im) :=
    (Complex.continuous_im.tendsto (v0 j)).comp (hv j)
  exact (hH i j).mul ((hure.mul hvre).add (huim.mul hvim))

@[simp] theorem realHermitianBlock_zero_left {m n : ℕ}
    (H : Fin m → Fin n → ℝ) (v : Fin n → ℂ) :
    realHermitianBlock H (fun _ => 0) v = 0 := by
  simp [realHermitianBlock]

@[simp] theorem realHermitianBlock_zero_right {m n : ℕ}
    (H : Fin m → Fin n → ℝ) (u : Fin m → ℂ) :
    realHermitianBlock H u (fun _ => 0) = 0 := by
  simp [realHermitianBlock]

/-- Full genus-g density from the four blocks of (Im Ω_t)⁻¹
and the coefficient vectors on the two components. -/
def fourBlockCanonicalDensity (gp gm : ℕ)
    (Hpp : Fin gp → Fin gp → ℝ)
    (Hpm : Fin gp → Fin gm → ℝ)
    (Hmp : Fin gm → Fin gp → ℝ)
    (Hmm : Fin gm → Fin gm → ℝ)
    (u : Fin gp → ℂ) (v : Fin gm → ℂ) : ℝ :=
  (realHermitianBlock Hpp u u +
    realHermitianBlock Hpm u v +
    realHermitianBlock Hmp v u +
    realHermitianBlock Hmm v v) / genusDenom gp gm

/-- Pointwise version of (4.24)->(5.3), prior to the component
normalization and the moving-domain integration. -/
theorem fourBlockCanonicalDensity_plus_tendsto
    {α : Type*} (F : Filter α) (gp gm : ℕ)
    (Hpp : α → Fin gp → Fin gp → ℝ)
    (Hpm : α → Fin gp → Fin gm → ℝ)
    (Hmp : α → Fin gm → Fin gp → ℝ)
    (Hmm : α → Fin gm → Fin gm → ℝ)
    (u : α → Fin gp → ℂ) (v : α → Fin gm → ℂ)
    (H0 : Fin gp → Fin gp → ℝ) (Hminus0 : Fin gm → Fin gm → ℝ)
    (u0 : Fin gp → ℂ)
    (hHpp : ∀ i j, Tendsto (fun t => Hpp t i j) F (nhds (H0 i j)))
    (hHpm : ∀ i j, Tendsto (fun t => Hpm t i j) F (nhds 0))
    (hHmp : ∀ i j, Tendsto (fun t => Hmp t i j) F (nhds 0))
    (hHmm : ∀ i j, Tendsto (fun t => Hmm t i j) F (nhds (Hminus0 i j)))
    (hu : ∀ i, Tendsto (fun t => u t i) F (nhds (u0 i)))
    (hv : ∀ i, Tendsto (fun t => v t i) F (nhds 0)) :
    Tendsto (fun t => fourBlockCanonicalDensity gp gm
      (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t) (v t)) F
      (nhds (realHermitianBlock H0 u0 u0 / genusDenom gp gm)) := by
  have hpp := realHermitianBlock_tendsto F Hpp u u H0 u0 u0
    hHpp hu hu
  have hpm := realHermitianBlock_tendsto F Hpm u v
    (fun _ _ => 0) u0 (fun _ => 0) hHpm hu hv
  have hmp := realHermitianBlock_tendsto F Hmp v u
    (fun _ _ => 0) (fun _ => 0) u0 hHmp hv hu
  have hmm := realHermitianBlock_tendsto F Hmm v v
    Hminus0 (fun _ => 0) (fun _ => 0) hHmm hv hv
  have hsum := ((hpp.add hpm).add hmp).add hmm
  have hquot := hsum.div_const (genusDenom gp gm)
  simpa only [fourBlockCanonicalDensity,
    realHermitianBlock_zero_left, realHermitianBlock_zero_right,
    add_zero] using hquot

/-- Purely algebraic genus-normalization ratio, with NO presumed
surface-dependent convergence. -/
theorem canonical_component_genus_factor
    (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (componentQuadratic : ℝ) :
    componentQuadratic / genusDenom gp gm =
      ((gp : ℝ) / genusDenom gp gm) *
        (componentQuadratic / (gp : ℝ)) := by
  have hgp0 : (gp : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hgp)
  have htot : genusDenom gp gm ≠ 0 :=
    ne_of_gt (genusDenom_pos gp gm hgp hgm)
  field_simp [hgp0, htot]
  ring

/-- Exact g_plus/g factor in the pointwise canonical density. -/
theorem canonical_component_density_plus_tendsto
    {α : Type*} (F : Filter α) (gp gm : ℕ)
    (hgp : 0 < gp) (hgm : 0 < gm)
    (Hpp : α → Fin gp → Fin gp → ℝ)
    (Hpm : α → Fin gp → Fin gm → ℝ)
    (Hmp : α → Fin gm → Fin gp → ℝ)
    (Hmm : α → Fin gm → Fin gm → ℝ)
    (u : α → Fin gp → ℂ) (v : α → Fin gm → ℂ)
    (H0 : Fin gp → Fin gp → ℝ) (Hminus0 : Fin gm → Fin gm → ℝ)
    (u0 : Fin gp → ℂ)
    (hHpp : ∀ i j, Tendsto (fun t => Hpp t i j) F (nhds (H0 i j)))
    (hHpm : ∀ i j, Tendsto (fun t => Hpm t i j) F (nhds 0))
    (hHmp : ∀ i j, Tendsto (fun t => Hmp t i j) F (nhds 0))
    (hHmm : ∀ i j, Tendsto (fun t => Hmm t i j) F (nhds (Hminus0 i j)))
    (hu : ∀ i, Tendsto (fun t => u t i) F (nhds (u0 i)))
    (hv : ∀ i, Tendsto (fun t => v t i) F (nhds 0)) :
    Tendsto (fun t => fourBlockCanonicalDensity gp gm
      (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t) (v t)) F
      (nhds (((gp : ℝ) / genusDenom gp gm) *
        (realHermitianBlock H0 u0 u0 / (gp : ℝ)))) := by
  rw [← canonical_component_genus_factor gp gm hgp hgm]
  exact fourBlockCanonicalDensity_plus_tendsto F gp gm
    Hpp Hpm Hmp Hmm u v H0 Hminus0 u0 hHpp hHpm hHmp hHmm hu hv

end ArithCoh.Archimedean.WentworthReverse
end
