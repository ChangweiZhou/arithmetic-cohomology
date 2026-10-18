module

public import RequestProject.Archimedean.WentworthCircleAbsDRealModes
public import RequestProject.Archimedean.WentworthCircleDiskGraphCore
public import Mathlib.Tactic.Module

set_option autoImplicit false

/-!
# The TRUE full signed Fourier |D| preserves real-valued circle Haar L²

Using the ORIGINAL complex Fourier basis, not an invented real Fourier
model, this proves that the pointwise real-part continuous projection
maps the maximal weighted |D| graph into itself, and commutes with |D|.

The proof first treats projected COMPLEX Fourier mode terms using the
already constructed REAL cosine/sine |D| eigenvectors. The existing
infinite signed Fourier graph expansion and closedness of its graph
then extend that identity to EVERY original maximal-domain input.

This proves that |D| maps the real-valued Haar L² maximal domain
to the real-valued Haar L² target; it is independent of the original
compact-surface geometric exterior DtN.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle

open WentworthCollar
open scoped Topology InnerProductSpace

/-- Applying the true real-part Haar projection to a COMPLEX scalar
multiple of any signed Fourier basis mode still produces a legitimate
maximal |D| graph eigenvector with the same |n| eigenvalue. -/
theorem realPartH_mode_smul_mem_absD
    (c : ℂ) (n : ℤ) :
    realPartH (c • mode n) ∈ absDDomain := by
  rw [realPartH_smul_mode]
  have hr := absDDomain.smul_mem (c.re : ℂ)
    (modePartH_re_mem_absDDomain n)
  have hi := absDDomain.smul_mem (c.im : ℂ)
    (modePartH_im_mem_absDDomain n)
  simpa only [Complex.real_smul] using absDDomain.sub_mem hr hi

theorem absD_realPartH_mode_smul
    (c : ℂ) (n : ℤ) :
    absD ⟨realPartH (c • mode n),
      realPartH_mode_smul_mem_absD c n⟩ =
      (frequency n : ℂ) • realPartH (c • mode n) := by
  let z : absDDomain :=
    (c.re : ℂ) •
      ⟨modePartH Complex.reCLM n, modePartH_re_mem_absDDomain n⟩ -
    (c.im : ℂ) •
      ⟨modePartH Complex.imCLM n, modePartH_im_mem_absDDomain n⟩
  have hz : (z : H) = realPartH (c • mode n) := by
    change (c.re : ℂ) • modePartH Complex.reCLM n -
      (c.im : ℂ) • modePartH Complex.imCLM n = _
    rw [realPartH_smul_mode]
    simp only [Complex.real_smul]
  have hsub : z =
      ⟨realPartH (c • mode n),
        realPartH_mode_smul_mem_absD c n⟩ :=
    Subtype.ext hz
  rw [← hsub]
  change absD z = (frequency n : ℂ) • (z : H)
  dsimp only [z]
  rw [absD_sub, absD_smul, absD_smul,
    absD_modePartH_re, absD_modePartH_im]
  module

/-- The full complex Fourier mode component's geometric real
projection COMMUTES with the REAL absolute-frequency multiplier. -/
theorem realPartH_smul_absD_mode
    (c : ℂ) (n : ℤ) :
    realPartH (c • ((frequency n : ℂ) • mode n)) =
      (frequency n : ℂ) • realPartH (c • mode n) := by
  calc
    realPartH (c • ((frequency n : ℂ) • mode n)) =
        realPartH ((frequency n : ℝ) • (c • mode n)) := by
      congr 1
      rw [Complex.real_smul]
      exact smul_comm _ _ _
    _ = (frequency n : ℝ) • realPartH (c • mode n) :=
      map_smul (realPartH : H →L[ℝ] H) (frequency n) _
    _ = (frequency n : ℂ) • realPartH (c • mode n) := by
      rw [Complex.real_smul]

/-- The exact projected SIGNED Fourier term lies in the true closed
maximal graph: both the first and second slots are actual Haar vectors. -/
theorem realPartH_signedFourierTerm_mem_absDGraph
    (c : ℂ) (n : ℤ) :
    (realPartH (c • mode n),
      realPartH (c • ((frequency n : ℂ) • mode n))) ∈
        absDGraph := by
  rw [realPartH_smul_absD_mode]
  exact (absDGraph_iff _).mpr
    ⟨⟨realPartH (c • mode n),
        realPartH_mode_smul_mem_absD c n⟩,
      Prod.ext rfl (absD_realPartH_mode_smul c n).symm⟩

/-- The real projection sends EVERY graph point of the TRUE
signed Fourier |D| into the SAME maximal graph. This is proved by
the signed Fourier graph expansion and graph closedness, not by an
unproved regularity theorem for real boundaries. -/
theorem realPartH_preserves_absDGraph (f : absDDomain) :
    (realPartH f.val, realPartH (absD f)) ∈ absDGraph := by
  let g (n : ℤ) : H × H :=
    (realPartH (coeff f.val n • mode n),
     realPartH (coeff f.val n • ((frequency n : ℂ) • mode n)))
  have hValue : HasSum
      (fun n : ℤ => realPartH (coeff f.val n • mode n))
      (realPartH f.val) :=
    realPartH.hasSum (hasSum_boundary_modes f.val)
  have hNormal : HasSum
      (fun n : ℤ =>
        realPartH (coeff f.val n • ((frequency n : ℂ) • mode n)))
      (realPartH (absD f)) := by
    have h : HasSum
        (fun n : ℤ =>
          coeff f.val n • ((frequency n : ℂ) • mode n))
        (absD f) := by
      convert hasSum_boundary_modes (absD f) using 1
      funext n
      rw [coeff_absD, smul_smul, mul_comm]
    exact realPartH.hasSum h
  have hSum : HasSum g (realPartH f.val, realPartH (absD f)) :=
    hValue.prodMk hNormal
  have hTerm (n : ℤ) : g n ∈ absDGraphSubmodule :=
    realPartH_signedFourierTerm_mem_absDGraph
      (coeff f.val n) n
  have hFin (s : Finset ℤ) :
      (∑ n ∈ s, g n) ∈ absDGraphSubmodule :=
    absDGraphSubmodule.sum_mem (fun n hn => hTerm n)
  exact absDGraph_closed.mem_of_tendsto
    (show Tendsto (fun s : Finset ℤ => ∑ n ∈ s, g n) atTop
      (𝓝 (realPartH f.val, realPartH (absD f))) from hSum)
    (Filter.Eventually.of_forall hFin)

/-- The real projection preserves the actual maximal signed Fourier
weighted ℓ² DOMAIN. -/
theorem realPartH_mem_absDDomain (f : absDDomain) :
    realPartH f.val ∈ absDDomain := by
  obtain ⟨g, hg⟩ :=
    (absDGraph_iff _).mp (realPartH_preserves_absDGraph f)
  have hx : realPartH f.val = g.val := congrArg Prod.fst hg
  rw [hx]
  exact g.property

/-- On the WHOLE true maximal signed Fourier domain, real-part
projection and |D| commute. -/
theorem absD_realPartH (f : absDDomain) :
    absD ⟨realPartH f.val, realPartH_mem_absDDomain f⟩ =
      realPartH (absD f) := by
  obtain ⟨g, hg⟩ :=
    (absDGraph_iff _).mp (realPartH_preserves_absDGraph f)
  have hx : realPartH f.val = g.val := congrArg Prod.fst hg
  have hy : realPartH (absD f) = absD g := congrArg Prod.snd hg
  have heq : g = ⟨realPartH f.val,
      realPartH_mem_absDDomain f⟩ := Subtype.ext hx.symm
  rw [← heq]
  exact hy.symm

/-- THE ACTUAL full signed Haar Fourier |D| sends REAL-valued
maximal-domain data to REAL-valued Haar output; crucial for the
self-adjoint geometric bounded-perturbation comparison. -/
theorem absD_mem_realBoundarySubspace
    (f : absDDomain)
    (hf : f.val ∈ realBoundarySubspace) :
    absD f ∈ realBoundarySubspace := by
  have hFix : realPartH f.val = f.val :=
    (mem_realBoundarySubspace_iff f.val).mp hf
  have hSub : ⟨realPartH f.val,
      realPartH_mem_absDDomain f⟩ = f :=
    Subtype.ext hFix
  have hComm := absD_realPartH f
  rw [hSub] at hComm
  exact (mem_realBoundarySubspace_iff (absD f)).mpr hComm.symm

end ArithCoh.Archimedean.WentworthCircle
end
