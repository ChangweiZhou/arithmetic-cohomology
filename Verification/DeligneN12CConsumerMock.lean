import RequestProject.Deligne.Noether.N12FreeLambda

/-! Mock of the consumer shapes (rr/FaltingsIfaceModuli.lean) with the same bodies, checking the
proof logic of docs/consumer_patches/FaltingsModuliBoundaryCoefficientsOneContent.lean. -/

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ArithCoh.Parshin ArithCoh.Deligne.Noether
open scoped nonZeroDivisors

namespace MockConsumer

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

end MockConsumer
