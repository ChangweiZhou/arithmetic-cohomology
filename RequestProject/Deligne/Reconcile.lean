import RequestProject.Deligne.ProjectiveLine
import RequestProject.Infrastructure.NormResultant

/-!
# Reconciliation of D3 with the earlier free-case infrastructure

D3's `nm_ofMonic_eq_resultant` (`Deligne/ProjectiveLine.lean`) states the same fact as the
earlier `Infrastructure/NormResultant.lean` (`norm_mk_eq_resultant`, proved with the Sylvester
map), which D3 should have reused. This file records that the two agree:
`nm_ofMonic_eq_algebraNorm` identifies D3's `N_{V(f)}(g)` with `Algebra.norm`, and
`nm_ofMonic_eq_resultant'` derives D3's statement from the earlier theorem.
-/

noncomputable section

open Polynomial

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

theorem nm_ofMonic_eq_algebraNorm (f : R[X]) (hf : f.Monic) (g : R[X]) :
    haveI : Module.Free R (AdjoinRoot f) := .of_basis (AdjoinRoot.powerBasis' hf).basis
    haveI : Module.Finite R (AdjoinRoot f) := .of_basis (AdjoinRoot.powerBasis' hf).basis
    (EffDiv.ofMonic f hf).nm g = Algebra.norm R (AdjoinRoot.mk f g) :=
  Nm_eq_algebraNorm (EffDiv.ofMonic f hf).rank (AdjoinRoot.powerBasis' hf).basis _

/-- D3's `nm_ofMonic_eq_resultant`, obtained from `Infrastructure.norm_mk_eq_resultant`. -/
theorem nm_ofMonic_eq_resultant' [Nontrivial R] (f : R[X]) (hf : f.Monic) (g : R[X]) (n : ℕ)
    (hg : g.natDegree ≤ n) :
    (EffDiv.ofMonic f hf).nm g = resultant f g f.natDegree n := by
  rw [nm_ofMonic_eq_algebraNorm]
  exact ArithCoh.Infrastructure.norm_mk_eq_resultant hf g hg

end ArithCoh.Deligne
