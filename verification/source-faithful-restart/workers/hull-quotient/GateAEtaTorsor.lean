import ActualThetaCoverEta

/-!
# From the fibres of a tower of Kummer (theta-root) torsors to `E` (Gate A, premise `E`)

The premise `E : CompatibleCoverEtaSystem A C H` of `JointNativeAt` is the all-`N` Kummer cocycle
of the theta-root covers `Ÿ_N → Ÿ` restricted to `H = Π_Ÿ`. This module isolates the passage from
the FIBRES of such a tower to `E`, with no choice of cocycle values:

* `KummerFibreTower`: for every `N : ℕ+` a fibre set `F N` with
  - an action `act N : H →* Perm (F N)` (in the application: the action of `H ≤ Π_Y ≤ Π_X` on the
    fibre of `Ÿ_N` — `Π_X` is the automorphism group of the fibre functor);
  - the multiplication action of the ACTUAL roots of unity `Mu N ⊆ (K̄_v)ˣ` on the fibre
    (`y ↦ ζ y` on `N`-th roots), free, and SEMILINEAR for the arithmetic action:
    `act g (ζ • y) = galoisMu (arithmetic A g) ζ • act g y`;
  - a marked fibre point `t N` whose `Mu N`-orbit is preserved by `H` (the torsor property over
    the fixed point of `Ÿ`), with open stabilizer (continuity of the fibre action);
  - level maps `F (N k) → F N` that are `H`-equivariant, send `ζ • y` to `ζ^k • ·` and the marked
    points to the marked points;
* `etaCocycle`: the cocycle `g ↦ ζ_g` with `g · t_N = ζ_g • t_N` (unique by freeness); its cocycle
  law is DERIVED from semilinearity, continuity from the open stabilizer;
* `etaSystem`: **the `CompatibleCoverEtaSystem`**, compatibility derived from the level maps.
-/

noncomputable section
universe u

namespace Iut.SourceFaithful.GateAEtaTorsor

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))

/-- A tower of Kummer torsor fibres over the marked fixed point, with the actual `μ_N`. -/
structure KummerFibreTower where
  F : ℕ+ → Type u
  act : ∀ N : ℕ+, H →* Equiv.Perm (F N)
  smul : ∀ N : ℕ+, Mu h27 D w N → F N → F N
  smul_one : ∀ (N : ℕ+) (y : F N), smul N 1 y = y
  smul_mul : ∀ (N : ℕ+) (a b : Mu h27 D w N) (y : F N), smul N (a * b) y = smul N a (smul N b y)
  free : ∀ (N : ℕ+) (a : Mu h27 D w N) (y : F N), smul N a y = y → a = 1
  semilinear : ∀ (N : ℕ+) (g : H) (a : Mu h27 D w N) (y : F N),
    act N g (smul N a y) = smul N (galoisMu h27 D w N (arithmetic h27 D w A g.1.1) a) (act N g y)
  t : ∀ N : ℕ+, F N
  orbit : ∀ (N : ℕ+) (g : H), ∃ a : Mu h27 D w N, act N g (t N) = smul N a (t N)
  isOpen_stabilizer : ∀ N : ℕ+, IsOpen {g : H | act N g (t N) = t N}
  lvl : ∀ N k : ℕ+, F (N * k) → F N
  lvl_act : ∀ (N k : ℕ+) (g : H) (y : F (N * k)), lvl N k (act (N * k) g y) = act N g (lvl N k y)
  lvl_smul : ∀ (N k : ℕ+) (a : Mu h27 D w (N * k)) (y : F (N * k)), lvl N k (smul (N * k) a y) = smul N (muPower h27 D w N k a) (lvl N k y)
  lvl_t : ∀ N k : ℕ+, lvl N k (t (N * k)) = t N

namespace KummerFibreTower

variable {h27 D w A C H} (T : KummerFibreTower h27 D w A C H)

theorem smul_injective (N : ℕ+) {a b : Mu h27 D w N} (h : T.smul N a (T.t N) = T.smul N b (T.t N)) :
    a = b := by
  have h' : T.smul N (b⁻¹ * a) (T.t N) = T.t N := by
    rw [T.smul_mul, h, ← T.smul_mul, inv_mul_cancel, T.smul_one]
  have := T.free N _ _ h'
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- The value `ζ_g` with `g · t_N = ζ_g • t_N`. -/
def value (N : ℕ+) (g : H) : Mu h27 D w N := Classical.choose (T.orbit N g)

theorem value_spec (N : ℕ+) (g : H) : T.act N g (T.t N) = T.smul N (T.value N g) (T.t N) :=
  Classical.choose_spec (T.orbit N g)

theorem value_eq (N : ℕ+) (g : H) (a : Mu h27 D w N)
    (h : T.act N g (T.t N) = T.smul N a (T.t N)) : T.value N g = a :=
  T.smul_injective N ((T.value_spec N g).symm.trans h)

theorem value_mul (N : ℕ+) (g g' : H) :
    T.value N (g * g') =
      galoisMu h27 D w N (arithmetic h27 D w A g.1.1) (T.value N g') * T.value N g := by
  apply T.value_eq
  rw [map_mul, Equiv.Perm.mul_apply, T.value_spec N g', T.semilinear, T.value_spec N g,
    T.smul_mul]

theorem value_continuous (N : ℕ+) : Continuous (T.value N) := by
  rw [continuous_discrete_rng]
  intro a
  rw [isOpen_iff_forall_mem_open]
  intro g hg
  refine ⟨(fun s => g * s) '' {s : H | T.act N s (T.t N) = T.t N}, ?_,
    (Homeomorph.mulLeft g).isOpenMap _ (T.isOpen_stabilizer N), ⟨1, by simp, mul_one g⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  change T.value N (g * s) = a
  apply T.value_eq
  rw [map_mul, Equiv.Perm.mul_apply, show T.act N s (T.t N) = T.t N from hs, T.value_spec]
  rw [show T.value N g = a from hg]

/-- **The Kummer cocycle of the tower at level `N`**, on the ORIGINAL `H`. -/
def etaCocycle (N : ℕ+) : CoverMuCocycle h27 D w A C H N where
  value := T.value N
  continuous_value := T.value_continuous N
  cocycle g g' := T.value_mul N g g'

theorem value_compat (N k : ℕ+) (g : H) :
    ((T.value (N * k) g).1) ^ (k : ℕ) = (T.value N g).1 := by
  have h : T.act N g (T.t N) = T.smul N (muPower h27 D w N k (T.value (N * k) g)) (T.t N) := by
    rw [← T.lvl_t N k, ← T.lvl_act, T.value_spec, T.lvl_smul]
  rw [T.value_eq N g _ h]
  rfl

/-- **`E` from a tower of Kummer torsor fibres**: the compatible all-`N` system on `H`. -/
def etaSystem : CompatibleCoverEtaSystem h27 D w A C H where
  eta N := T.etaCocycle N
  compatible N k g := T.value_compat N k g

end KummerFibreTower

end Iut.SourceFaithful.GateAEtaTorsor

#print axioms Iut.SourceFaithful.GateAEtaTorsor.KummerFibreTower.etaSystem
