module

public import RequestProject.PNCohomology.CechLaurent

/-!
# The normalized prefix–suffix trace pairing on Laurent Čech cochains

On the Laurent Čech cochains of the standard cover of `ℙᴺ`, pair a cochain of
cardinality `p + 1` with one of cardinality `N + 1 - p` by multiplying (Laurent
convolution) the component on the prefix `{0, …, p}` with the component on the
suffix `{p, …, N}` and extracting the coefficient of `X₀⁻¹ ⋯ X_N⁻¹`:

`laurentPairing p x y = [X^{-𝟙}] (x {0,…,p} · y {p,…,N})`.

This is the top component of the Alexander–Whitney cup product followed by the
residue coefficient. The main result is the differential identity

`laurentPairing (p+1) (d x) y + (-1)^p · laurentPairing p x (d y) = 0`

for admissible cochains. Its proof is direct: every term of either expansion that
omits an index `i` other than the cut point is regular in `X_i` on both factors,
so has no `X_i⁻¹`; the two surviving terms carry opposite signs. Multiplication by
a common Laurent polynomial is transposed by the pairing.

Everything here is algebra on finitely supported Laurent sums; the transport to the
actual Čech complexes of the twisting sheaves is a separate step.
-/

@[expose] public section
noncomputable section

open Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {N : ℕ} {R : Type*} [CommRing R]

/-! ### Prefixes, suffixes and the residue exponent -/

/-- The prefix `{0, …, p}` of `Fin (N + 1)`. -/
def pre (N p : ℕ) : Finset (Fin (N + 1)) := univ.filter fun i => (i : ℕ) ≤ p

/-- The suffix `{p, …, N}` of `Fin (N + 1)`. -/
def suf (N p : ℕ) : Finset (Fin (N + 1)) := univ.filter fun i => p ≤ (i : ℕ)

@[simp] lemma mem_pre {p : ℕ} {i : Fin (N + 1)} : i ∈ pre N p ↔ (i : ℕ) ≤ p := by
  simp [pre]

@[simp] lemma mem_suf {p : ℕ} {i : Fin (N + 1)} : i ∈ suf N p ↔ p ≤ (i : ℕ) := by
  simp [suf]

/-- The exponent vector `(-1, …, -1)` of `X₀⁻¹ ⋯ X_N⁻¹`. -/
def topExp (N : ℕ) : Fin (N + 1) → ℤ := fun _ => -1

end ArithCoh.PNSerre
