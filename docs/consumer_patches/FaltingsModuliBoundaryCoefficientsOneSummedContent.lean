import FaltingsIfaceModuliSummed
import FaltingsModuliBoundaryCoefficientsOneContent -- sibling patch (`faltingsModuliFreeLambdaNormalization`)
import RequestProject.Deligne.Noether.N12SummedDegree

/-! # The logical content of `FaltingsModuliBoundaryCoefficientsOneSummed` (Deligne, wN12)

NOT a proof of N12. It records, on the consumer's objects, what the summed row says.

* `…Summed_iff_perCurve` (`Iff.rfl`): the row is `∃ c, ∀ K X, genus → N12Summed (Mumford line)
  (nodeCount X) (δ_N X) c`.
* `…Summed_iff_degree`: the row ⇔ (every `X` has a section of its Mumford line with divisor
  `Σ nodeCount_v · v`) ∧ `∃ c, ∀ K X`, `deg(Mumford line) = Σᶠ_v nodeCount_v log q_v + Σ_w ε_w (δ(X_w) + c)`.
  So the summed form leaves NO per-curve freedom: the section enters only through its divisor
  (`n12_sum_logNorm_indep`: units are killed by the product formula), and the constant is
  pinned by each curve (`n12Summed_const_eq`). With `deg λ₁ = χ(ω̂)`, `deg λ₂ = χ(ω̂+ω̂)` the
  degree equation is the arithmetic Noether formula with the archimedean term `δ(X_w) + c`;
  its uniformity in `X` is the content (Faltings p.416).
* `…Summed_freeLambda_iff`: at free λ-fields the summed row is again only finiteness of the
  nodal places (must never be cited as N12).

UNCOMPILED here (closure too large for this disk); logic checked on the same-body mock
`Verification/DeligneN12SConsumerMock.lean` (receipt N12S).
-/
noncomputable section
set_option autoImplicit false
open NumberField IsDedekindDomain ArithCoh.Parshin ArithCoh.Deligne.Noether

namespace ArithCoh.Faltings.Noether

theorem faltingsModuliBoundaryCoefficientsOneSummed_iff_perCurve (g : ℕ)
    (N : FaltingsModuliNormalization g) :
    FaltingsModuliBoundaryCoefficientsOneSummed g N ↔
      ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
        FaltingsModuliHasGenus N X g →
        N12Summed (n12MumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X))
          (fun v => faltingsNoetherNodeCount X.C₀ v) (faltingsModuliDelta N X) c :=
  Iff.rfl

theorem faltingsModuliBoundaryCoefficientsOneSummed_iff_degree (g : ℕ)
    (N : FaltingsModuliNormalization g) :
    FaltingsModuliBoundaryCoefficientsOneSummed g N ↔
      (∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
        FaltingsModuliHasGenus N X g →
        ∃ s : K, s ≠ 0 ∧ ∀ v, faltingsNoetherSectionOrd
          (faltingsMumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) s v =
            (faltingsNoetherNodeCount X.C₀ v : ℤ)) ∧
      ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
        FaltingsModuliHasGenus N X g →
        (faltingsMumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)).degree =
          (∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c) := by
  have hfd : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) =
        ∑ᶠ v : HeightOneSpectrum (𝓞 K),
          (faltingsNoetherNodeCount X.C₀ v : ℝ) * Real.log (n12ResidueCard v : ℝ) :=
    fun K _ _ X => finsum_congr fun v => by rw [faltingsNoetherFiniteDelta]; exact mul_comm _ _
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun K _ _ X hX => ((n12Summed_iff_degree _ _ _ _).mp (hc K X hX)).1,
      c, fun K _ _ X hX => ?_⟩
    rw [hfd K X]
    exact ((n12Summed_iff_degree _ _ _ _).mp (hc K X hX)).2
  · rintro ⟨hcl, c, hc⟩
    refine ⟨c, fun K _ _ X hX => (n12Summed_iff_degree _ _ _ _).mpr ⟨hcl K X hX, ?_⟩⟩
    have := hc K X hX
    rw [hfd K X] at this
    exact this

theorem faltingsModuliBoundaryCoefficientsOneSummed_freeLambda_iff {g : ℕ}
    (N : FaltingsModuliNormalization g) :
    FaltingsModuliBoundaryCoefficientsOneSummed g (faltingsModuliFreeLambdaNormalization N) ↔
      ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
        FaltingsModuliHasGenus N X g →
        (Function.support fun v => faltingsNoetherNodeCount X.C₀ v).Finite := by
  constructor
  · rintro ⟨c, hc⟩ K _ _ X hX
    exact n12Summed_support_finite (hc K X hX)
  · intro h
    exact ⟨0, fun K _ _ X hX => (n12Summed_freeLambda_iff _ _).mpr (h K X hX)⟩

end ArithCoh.Faltings.Noether
