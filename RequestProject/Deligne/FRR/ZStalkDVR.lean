import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! # Stalks of a regular arithmetic surface at horizontal curves are DVRs (worker wF1, row Z15 (a))

Mathlib only.
* `frrZ_stalk_dim_add_one_le`: `x ⤳ y`, `x ≠ y` ⇒ `dim O_{X,x} + 1 ≤ dim O_{X,y}` (same proof as FRR's
  `arakelovStalk_dim_add_one_le`, under a new name).
* `frrZ_exists_specialization`: for `f : X ⟶ Spec R` universally closed, `R` a domain that is not a field,
  a point over `⊥` has a proper specialisation.
* `frrZ_isDVR_of_regular_dim_one`: a Noetherian local domain with `spanFinrank 𝔪 = dim = 1` is a DVR.
* **`frrZ_stalk_isDVR`**: `y` not generic, `y ⤳ m ≠ y`, `dim O_{X,m} ≤ 2`, `O_{X,y}` Noetherian and regular
  ⇒ `O_{X,y}` is a DVR.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Deligne.FRR
universe u

/-- A proper specialisation raises the dimension of the stalk (heights in an affine open). -/
theorem frrZ_stalk_dim_add_one_le {X : Scheme.{u}} {x y : X} (hxy : x ⤳ y) (hne : x ≠ y) :
    ringKrullDim (X.presheaf.stalk x) + 1 ≤ ringKrullDim (X.presheaf.stalk y) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hU' : IsAffineOpen U := hU
  have hxU : x ∈ U := hxy.mem_open U.isOpen hyU
  let P := hU'.primeIdealOf ⟨x, hxU⟩
  let Q := hU'.primeIdealOf ⟨y, hyU⟩
  have hdx : ringKrullDim (X.presheaf.stalk x) = P.asIdeal.height := by
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxU⟩ : U)
    haveI := hU'.isLocalization_stalk ⟨x, hxU⟩
    exact IsLocalization.AtPrime.ringKrullDim_eq_height P.asIdeal (X.presheaf.stalk x)
  have hdy : ringKrullDim (X.presheaf.stalk y) = Q.asIdeal.height := by
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hyU⟩ : U)
    haveI := hU'.isLocalization_stalk ⟨y, hyU⟩
    exact IsLocalization.AtPrime.ringKrullDim_eq_height Q.asIdeal (X.presheaf.stalk y)
  have hsp : (⟨x, hxU⟩ : U) ⤳ ⟨y, hyU⟩ :=
    (Topology.IsInducing.subtypeVal.specializes_iff).mp hxy
  have hPQ : P ≤ Q := (PrimeSpectrum.le_iff_specializes P Q).mpr
    (hsp.map hU'.isoSpec.hom.continuous)
  have hPQne : P ≠ Q := by
    intro h
    apply hne
    have h1 := hU'.fromSpec_primeIdealOf ⟨x, hxU⟩
    have h2 := hU'.fromSpec_primeIdealOf ⟨y, hyU⟩
    change hU'.fromSpec P = x at h1
    change hU'.fromSpec Q = y at h2
    rw [← h1, ← h2, h]
  have hlt : P.asIdeal < Q.asIdeal :=
    lt_of_le_of_ne hPQ (fun h => hPQne (PrimeSpectrum.ext h))
  rw [hdx, hdy, Ideal.height_eq_primeHeight, Ideal.height_eq_primeHeight]
  exact_mod_cast Ideal.primeHeight_add_one_le_of_lt hlt

/-- Over a domain `R` that is not a field, a point over `⊥` of a universally closed `X → Spec R`
specialises to a point over a maximal ideal. -/
theorem frrZ_exists_specialization {R : Type u} [CommRing R] [IsDomain R] (hR : ¬ IsField R) {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [UniversallyClosed f] (y : X) (hy : (f y).asIdeal = ⊥) :
    ∃ m : X, y ⤳ m ∧ m ≠ y := by
  have hcl : IsClosed (f '' closure {y}) := f.isClosedMap _ isClosed_closure
  obtain ⟨M, hMmax⟩ := Ideal.exists_maximal R
  have hMne : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hMmax hR
  have hsp : f y ⤳ (⟨M, hMmax.isPrime⟩ : PrimeSpectrum R) := by
    rw [← PrimeSpectrum.le_iff_specializes]
    change (f y).asIdeal ≤ M
    rw [hy]; exact bot_le
  obtain ⟨m, hm, hmM⟩ := hsp.mem_closed hcl ⟨y, subset_closure rfl, rfl⟩
  refine ⟨m, specializes_iff_mem_closure.mpr hm, ?_⟩
  intro hmy
  apply hMne
  rw [hmy] at hmM
  have h := congrArg PrimeSpectrum.asIdeal hmM
  change (f y).asIdeal = M at h
  rw [← h, hy]

/-- A regular Noetherian local domain of dimension `1` (`spanFinrank 𝔪 = dim = 1`) is a DVR. -/
theorem frrZ_isDVR_of_regular_dim_one (O : Type u) [CommRing O] [IsDomain O] [IsLocalRing O]
    [IsNoetherianRing O] (hdim : ringKrullDim O = 1)
    (hreg : ((IsLocalRing.maximalIdeal O).spanFinrank : WithBot ℕ∞) = ringKrullDim O) :
    IsDiscreteValuationRing O := by
  have hF : ¬ IsField O := fun h => by
    rw [ringKrullDim_eq_zero_of_isField h] at hdim; exact zero_ne_one hdim
  have h1 : (IsLocalRing.maximalIdeal O).spanFinrank = 1 := by
    rw [hdim] at hreg; exact_mod_cast hreg
  obtain ⟨s, hs, hspan⟩ :=
    Submodule.FG.exists_span_set_encard_eq_spanFinrank (IsNoetherian.noetherian (R := O) (M := O) (IsLocalRing.maximalIdeal O))
  rw [h1, Nat.cast_one, Set.encard_eq_one] at hs
  obtain ⟨a, rfl⟩ := hs
  have hP : (IsLocalRing.maximalIdeal O).IsPrincipal := ⟨a, hspan.symm⟩
  exact ((IsDiscreteValuationRing.TFAE O hF).out 4 0).mp hP

/-- **The stalk at a non-generic point `y` with a proper specialisation `y ⤳ m` is a DVR**, when
all stalks have dimension `≤ 2` and `O_{X,y}` is regular (`spanFinrank 𝔪 = dim`). -/
theorem frrZ_stalk_isDVR {X : Scheme.{u}} [IsIntegral X] (y : X) (hy : y ≠ genericPoint X)
    {m : X} (hym : y ⤳ m) (hmy : m ≠ y) (hdim : ringKrullDim (X.presheaf.stalk m) ≤ 2)
    [IsNoetherianRing (X.presheaf.stalk y)]
    (hreg : ((IsLocalRing.maximalIdeal (X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk y)) :
    IsDiscreteValuationRing (X.presheaf.stalk y) := by
  refine frrZ_isDVR_of_regular_dim_one _ ?_ hreg
  have hlow : 0 + 1 ≤ ringKrullDim (X.presheaf.stalk y) :=
    le_trans (by gcongr; exact ringKrullDim_nonneg_of_nontrivial)
      (frrZ_stalk_dim_add_one_le ((genericPoint_spec X).specializes (Set.mem_univ y)) (Ne.symm hy))
  have hup : ringKrullDim (X.presheaf.stalk y) + 1 ≤ 2 :=
    (frrZ_stalk_dim_add_one_le hym (Ne.symm hmy)).trans hdim
  have hne : ringKrullDim (X.presheaf.stalk y) ≠ ⊥ :=
    (lt_of_lt_of_le (WithBot.bot_lt_coe _) hlow).ne'
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← hn] at hlow hup ⊢
  rw [show (2 : WithBot ℕ∞) = ((2 : ℕ∞) : WithBot ℕ∞) from rfl, ← WithBot.coe_one,
    ← WithBot.coe_add] at hup
  rw [zero_add, ← WithBot.coe_one] at hlow
  have hn2 : n + 1 ≤ 2 := WithBot.coe_le_coe.mp hup
  have hn1 : 1 ≤ n := WithBot.coe_le_coe.mp hlow
  have hntop : n ≠ ⊤ := by rintro rfl; simp at hn2
  obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.mp hntop
  have hk2 : k + 1 ≤ 2 := by exact_mod_cast hn2
  have hk1 : 1 ≤ k := by exact_mod_cast hn1
  have hk : k = 1 := by omega
  subst hk
  rfl

end ArithCoh.Deligne.FRR
