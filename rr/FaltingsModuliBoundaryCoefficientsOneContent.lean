import FaltingsIfaceModuli
import RequestProject.Deligne.Noether.N12FreeLambda

/-! # The logical content of `FaltingsModuliBoundaryCoefficientsOne` (Deligne session, wN12)

This is NOT a proof of N12. It records, on the consumer's own objects, what the row says.

* `faltingsModuliBoundaryCoefficientsOne_iff_perCurve` (`Iff.rfl`): the row is
  `∃ c, ∀ K X, genus → N12PerCurve (Mumford line of N's λ-fields) (nodeCount X) (δ_N X) c`.
  By `ArithCoh.Deligne.Noether.n12PerCurve_iff` this says: for each `X`, the metrized Mumford
  line of `N.lambdaOmega K X`, `N.lambdaOmega2 K X` is, up to a coordinate change by `s ∈ K^×`,
  `O(Σ_v nodeCount_v · v)` with metric `exp(δ(X_w) + c)`; and `n12PerCurve_shift_iff` shows the
  metrics are then pinned up to units and one constant.
* `faltingsModuliBoundaryCoefficientsOne_freeLambda_iff`: at the normalization obtained from
  ANY `N` by replacing only the two λ-fields with `𝟙` and the dual node line, the row is
  equivalent to "each `X` of genus `g` has finitely many singular fibres". So the row has no
  content independent of the definition of the canonical λ-lines (the Theorem-1 metrized
  Hodge determinants `λ(p_*ω)`, `λ(p_*ω^{⊗2})`), which are not yet defined in the tree.
  It must therefore be asserted/proved only at the canonical `N`, once those fields are
  definitions; the free-λ instance must never be cited as N12.

UNCOMPILED in the Deligne worktree (the import closure of `FaltingsIfaceModuli` does not fit on
disk there). The proofs were checked against a mock of the consumer's shapes with the same
bodies (scratch `Mock.lean`, receipt N12C); the abstract lemmas are compiled (receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N12C_content.txt`).
-/
noncomputable section
set_option autoImplicit false
open NumberField IsDedekindDomain ArithCoh.Parshin ArithCoh.Deligne.Noether

namespace ArithCoh.Faltings.Noether

/-- The row, unfolded (definitional). -/
theorem faltingsModuliBoundaryCoefficientsOne_iff_perCurve (g : ℕ)
    (N : FaltingsModuliNormalization g) :
    FaltingsModuliBoundaryCoefficientsOne g N ↔
      ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
        FaltingsModuliHasGenus N X g →
        N12PerCurve (n12MumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X))
          (fun v => faltingsNoetherNodeCount X.C₀ v) (faltingsModuliDelta N X) c :=
  Iff.rfl

/-- `N` with only its λ-fields replaced by `𝟙` and the dual node line (NOT the canonical `N`). -/
def faltingsModuliFreeLambdaNormalization {g : ℕ} (N : FaltingsModuliNormalization g) :
    FaltingsModuliNormalization g :=
  { N with
    lambdaOmega := fun _ _ _ _ => MetrizedFractionalLine.unit
    lambdaOmega2 := fun _ _ _ X =>
      n12FreeLambda2 (fun v => faltingsNoetherNodeCount X.C₀ v) (faltingsModuliDelta N X) }

/-- At free λ-fields the row is equivalent to finiteness of the singular fibres. -/
theorem faltingsModuliBoundaryCoefficientsOne_freeLambda_iff {g : ℕ}
    (N : FaltingsModuliNormalization g) :
    FaltingsModuliBoundaryCoefficientsOne g (faltingsModuliFreeLambdaNormalization N) ↔
      ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
        FaltingsModuliHasGenus N X g →
        (Function.support fun v => faltingsNoetherNodeCount X.C₀ v).Finite := by
  constructor
  · rintro ⟨c, hc⟩ K _ _ X hX
    exact n12PerCurve_support_finite (hc K X hX)
  · intro h
    exact ⟨0, fun K _ _ X hX => (n12PerCurve_freeLambda_iff _ _).mpr (h K X hX)⟩

end ArithCoh.Faltings.Noether
