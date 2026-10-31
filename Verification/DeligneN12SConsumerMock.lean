import RequestProject.Deligne.Noether.N12SummedDegree

/-! Mock of the consumer shapes (rr/FaltingsIfaceModuli.lean) with the same bodies, checking the summed adapter
proof logic of docs/consumer_patches/FaltingsModuliBoundaryCoefficientsOneSummedContent.lean. -/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ArithCoh.Parshin ArithCoh.Deligne.Noether
open scoped nonZeroDivisors

namespace MockConsumerSummed

structure Surf (K : Type) [Field K] [NumberField K] where
  nc : HeightOneSpectrum (𝓞 K) → ℕ

structure Norm (g : ℕ) where
  P : ∀ (K : Type) [Field K] [NumberField K] (X : Surf K), InfinitePlace K → ℝ
  lambdaOmega : ∀ (K : Type) [Field K] [NumberField K] (_X : Surf K), MetrizedFractionalLine K
  lambdaOmega2 : ∀ (K : Type) [Field K] [NumberField K] (_X : Surf K), MetrizedFractionalLine K

variable {g : ℕ}

def delta (N : Norm g) {K : Type} [Field K] [NumberField K] (X : Surf K) (w : InfinitePlace K) :
    ℝ := N.P K X w

def HasGenus (N : Norm g) {K : Type} [Field K] [NumberField K] (X : Surf K) (g' : ℕ) : Prop :=
  ∀ w, N.P K X w = g'

def sOrd {K : Type} [Field K] [NumberField K] (L : MetrizedFractionalLine K) (s : K)
    (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹)

def sLog {K : Type} [Field K] [NumberField K] (L : MetrizedFractionalLine K) (s : K)
    (w : InfinitePlace K) : ℝ :=
  Real.log (w s) + L.logMetric w

def mLine {K : Type} [Field K] [NumberField K] (lam1 lam2 : MetrizedFractionalLine K) :
    MetrizedFractionalLine K :=
  (lam1.tensorPower 13).tensor lam2.dual

def BCO (g : ℕ) (N : Norm g) : Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : Surf K),
    HasGenus N X g →
    ∃ s : K, s ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        sOrd (mLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) s v = (X.nc v : ℤ)) ∧
      ∀ w : InfinitePlace K,
        -sLog (mLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) s w = delta N X w + c

theorem bco_iff (g : ℕ) (N : Norm g) :
    BCO g N ↔ ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : Surf K),
      HasGenus N X g →
      N12PerCurve (n12MumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X))
        (fun v => X.nc v) (delta N X) c :=
  Iff.rfl

def freeN (N : Norm g) : Norm g :=
  { N with
    lambdaOmega := fun _ _ _ _ => MetrizedFractionalLine.unit
    lambdaOmega2 := fun _ _ _ X => n12FreeLambda2 (fun v => X.nc v) (delta N X) }

theorem bco_free_iff (N : Norm g) :
    BCO g (freeN N) ↔ ∀ (K : Type) [Field K] [NumberField K] (X : Surf K),
      HasGenus N X g → (Function.support fun v => X.nc v).Finite := by
  constructor
  · rintro ⟨c, hc⟩ K _ _ X hX
    exact n12PerCurve_support_finite (hc K X hX)
  · intro h
    exact ⟨0, fun K _ _ X hX => (n12PerCurve_freeLambda_iff _ _).mpr (h K X hX)⟩

def BCOSummed (g : ℕ) (N : Norm g) : Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : Surf K),
    HasGenus N X g →
    ∃ s : K, s ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        sOrd (mLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) s v = (X.nc v : ℤ)) ∧
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
          -sLog (mLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) s w =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * (delta N X w + c)

theorem bcoSummed_iff (g : ℕ) (N : Norm g) :
    BCOSummed g N ↔ ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : Surf K),
      HasGenus N X g →
      N12Summed (n12MumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X))
        (fun v => X.nc v) (delta N X) c :=
  Iff.rfl

theorem bcoSummed_iff_degree (g : ℕ) (N : Norm g) :
    BCOSummed g N ↔
      (∀ (K : Type) [Field K] [NumberField K] (X : Surf K), HasGenus N X g →
        ∃ s : K, s ≠ 0 ∧ ∀ v, n12SectionOrd
          (n12MumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) s v = (X.nc v : ℤ)) ∧
      ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : Surf K), HasGenus N X g →
        (n12MumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)).degree =
          (∑ᶠ v : HeightOneSpectrum (𝓞 K), (X.nc v : ℝ) * Real.log (n12ResidueCard v : ℝ)) +
            ∑ w : InfinitePlace K, (w.mult : ℝ) * (delta N X w + c) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun K _ _ X hX => ((n12Summed_iff_degree _ _ _ _).mp (hc K X hX)).1,
      c, fun K _ _ X hX => ((n12Summed_iff_degree _ _ _ _).mp (hc K X hX)).2⟩
  · rintro ⟨hcl, c, hc⟩
    exact ⟨c, fun K _ _ X hX => (n12Summed_iff_degree _ _ _ _).mpr ⟨hcl K X hX, hc K X hX⟩⟩

theorem bcoSummed_free_iff (N : Norm g) :
    BCOSummed g (freeN N) ↔ ∀ (K : Type) [Field K] [NumberField K] (X : Surf K),
      HasGenus N X g → (Function.support fun v => X.nc v).Finite := by
  constructor
  · rintro ⟨c, hc⟩ K _ _ X hX
    exact n12Summed_support_finite (hc K X hX)
  · intro h
    exact ⟨0, fun K _ _ X hX => (n12Summed_freeLambda_iff _ _).mpr (h K X hX)⟩

def resCard {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.card (𝓞 K ⧸ v.asIdeal)

def finDelta {K : Type} [Field K] [NumberField K] (X : Surf K) (v : HeightOneSpectrum (𝓞 K)) :
    ℝ := Real.log (resCard v : ℝ) * (X.nc v : ℝ)

/-- The `finiteDelta` rewriting step of the real adapter. -/
theorem finDelta_sum {K : Type} [Field K] [NumberField K] (X : Surf K) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), finDelta X v) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), (X.nc v : ℝ) * Real.log (n12ResidueCard v : ℝ) :=
  finsum_congr fun v => by rw [finDelta]; exact mul_comm _ _

end MockConsumerSummed
