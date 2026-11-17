import RequestProject.Zhang.StacksInputs
import RequestProject.Zhang.FibreTwistActual
import Mathlib.AlgebraicGeometry.Fiber

/-!
# Zhang (1992), §4: fibre cohomology inputs from Axiom Math's Stacks library

Zhang's Theorem 4.1 and Lemma 4.2, and the `H¹ = 0` step of `1.5 ⇒ 1.3`,
compare the cohomology of `L^{⊗ n} ⊗ M` on the arithmetic surface
`f : X → Spec 𝓞_K` with the cohomology on its fibres `X_s`. This module
states the needed facts about fibres as named input `Prop`s mirroring the
Stacks declarations (commit `c496df0d9`), in the API conventions of
`StacksInputs.lean`:

* the fibre is Mathlib's `C.f.fiber s` with `C.f.fiberι s : X_s ⟶ X` and
  `C.f.fiberToSpecResidueField s : X_s ⟶ Spec κ(s)`;
* the fibre of `O(E)` is `(Scheme.Modules.pullback (C.f.fiberι s)).obj O(E)`;
* its cohomology is the repository's `HR` over `κ(s)` (`fibreH`), and the
  fibre Betti number is `dim_{κ(s)}` of it (`fibreBetti`), as in Stacks's
  `AlgebraicGeometry.FibreBetti.fibreBetti`.

Proved here from the inputs: `fibreChi_eq_generic` (χ of every fibre equals
χ of the generic fibre), **`h1_vanishing_of_fibres`** (Zhang's `H¹ = 0`
step: if `H¹` vanishes on every closed fibre, then `H¹(X, O(E)) = 0`, by
top-degree base change and Nakayama over the Dedekind domain `𝓞_K`), and
**`h1_vanishing_of_fibrewise_positive`**: a divisor of positive degree on
every vertical component has `H¹(X, O(nD + E)) = 0` for `n ≫ 0`. The input
`StacksSerreVanishingFibres` is stated with one bound `n₀` for all closed
fibres at once, which is what 0D2N + 0B5T(4) give on `X` (Serre vanishing on
each fibre separately would not give a uniform bound).
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open AlgebraicGeometry CategoryTheory NumberField ArithCoh.Curves ArithCoh.Faltings
  ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The base `Spec 𝓞_K`. -/
abbrev ZBase (K : Type) [Field K] [NumberField K] : Scheme := Spec (CommRingCat.of (𝓞 K))

/-- The restriction `L|_{X_s}` of a module to the fibre over `s`. -/
abbrev fibreModule (s : ZBase K) (L : C.X.Modules) : (C.f.fiber s).Modules :=
  (Scheme.Modules.pullback (C.f.fiberι s)).obj L

/-- `Hᵠ(X_s, L|_{X_s})` as a `κ(s)`-module. -/
abbrev fibreH (s : ZBase K) (L : C.X.Modules) (q : ℕ) : Type :=
  HR (R := ((ZBase K).residueField s : Type)) (baseHom (C.f.fiberToSpecResidueField s))
    (fibreModule C s L) q

/-- The fibre Betti number `β_q(s) = dim_{κ(s)} Hᵠ(X_s, L_s)`. -/
def fibreBetti (s : ZBase K) (L : C.X.Modules) (q : ℕ) : ℕ :=
  Module.finrank ((ZBase K).residueField s) (fibreH C s L q)

/-- The fibre Euler characteristic `χ(X_s, L_s) = β₀ − β₁` (fibres are
curves, `Hᵠ = 0` for `q ≥ 2` by `StacksFibreVanishingAboveDimension`). -/
def fibreChi (s : ZBase K) (L : C.X.Modules) : ℤ :=
  (fibreBetti C s L 0 : ℤ) - fibreBetti C s L 1

/-- **Input (Stacks 02UZ): Grothendieck vanishing on the fibres.**
`Hᵠ(X_s, ℱ) = 0` for `q > 1` on the one-dimensional fibres (`relDimOne`).
Source: `AlgebraicGeometry.isZero_cohomologyOverField_of_topologicalKrullDim_le`
(Curves/VanishingResults/DualizingExtension.lean, Tag 02UZ, `X` proper over a
field of dimension `≤ d`), with the 03FD comparison. -/
def StacksFibreVanishingAboveDimension : Prop :=
  ∀ (E : RR.Divisor C) (s : ZBase K) (q : ℕ), 1 < q →
    Subsingleton (fibreH C s (RR.divisorSheaf C hregular hdim E) q)

/-- **Input (Stacks 0B5T(3) over `κ(s)`): fibre cohomology is finite-dimensional.**
Source: `moduleFinite_cohomology_of_isProper` (ProperAmpleCohomology/CohomologyFinite.lean,
Tag 02O6) for the proper `X_s → Spec κ(s)`. -/
def StacksFibreCohomologyFinite : Prop :=
  ∀ (E : RR.Divisor C) (s : ZBase K) (q : ℕ),
    Module.Finite ((ZBase K).residueField s) (fibreH C s (RR.divisorSheaf C hregular hdim E) q)

/-- **Input (Stacks 0BDJ, with 0B91): the fibre Euler characteristic is
locally constant**, hence constant on the connected base `Spec 𝓞_K`.
Source: `isLocallyConstant_chiDerivedFibre` (Perfect/DerivedFibreEulerCharacteristic.lean,
Tag 0BDJ) applied to the perfect object `Rf_* O(E)` (`f` proper flat of
finite presentation, `O(E)` flat over the base); 0B91
(`fibreBetti_eq_derivedFiberBetti`, Perfect/FibreBettiNumbersCohomologyBaseChange.lean)
identifies the derived-fibre Betti numbers with `fibreBetti`. -/
def StacksFibreEulerConstant : Prop :=
  ∀ (E : RR.Divisor C) (s t : ZBase K),
    fibreChi C s (RR.divisorSheaf C hregular hdim E) = fibreChi C t (RR.divisorSheaf C hregular hdim E)

/-- **Input (Stacks 0BDN (2)): fibre Betti numbers are upper semicontinuous.**
Source: `AlgebraicGeometry.FibreBetti.fibreBetti_baseChange_upperSemicontinuous_isLocallyConstructible`
(Perfect/FibreBettiNumbersCohomologyBaseChange.lean, Tag 0BDN), clause (2).
(Clause (1), base change, is not stated: the repository has no base-change
maps of fibres.) -/
def StacksFibreBettiSemicontinuous : Prop :=
  ∀ (E : RR.Divisor C) (q : ℕ),
    UpperSemicontinuous (fun s : ZBase K => (fibreBetti C s (RR.divisorSheaf C hregular hdim E) q : ℕ))

/-- **Input (Stacks 0EX3 (c), top degree): base change for `H¹`.** For a
closed point `s` with ideal `𝔭 = s.asIdeal`, `H¹(X, ℱ) ⊗ κ(s) ≅ H¹(X_s, ℱ_s)`
(cohomology is top in degree one); in particular `H¹(X_s, ℱ_s) = 0` forces
`H¹(X, ℱ) = 𝔭 · H¹(X, ℱ)`. Source: [Stacks, Tag 0EX3] (TopDegreeBaseChange/,
e.g. `isIso_topDirectImageBaseChangeMap_of_isPullback_of_one_tmul` in
BaseChangeConclusion.lean). Note: at commit `c496df0d9` Stacks proves
conclusion (c) of 0EX3 only from two further hypotheses (bijectivity of the
Eilenberg–Watts map and pure-tensor agreement), so this input is not yet a
single Stacks theorem. -/
def StacksTopDegreeBaseChange : Prop :=
  ∀ (E : RR.Divisor C) (s : ZBase K),
    Subsingleton (fibreH C s (RR.divisorSheaf C hregular hdim E) 1) →
      (⊤ : Submodule (𝓞 K) (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim E) 1)) ≤
        s.asIdeal • ⊤

/-- **Input (Stacks 0B5Y + 0D2N + 0B5T(4)): Serre vanishing on the closed
fibres, uniformly.** If `O(D)` has positive native degree on every vertical
component, then for every `E` there is one `n₀` with
`H¹(X_s, O(nD + E)_s) = 0` for all `n ≥ n₀` and all closed points `s`.
Source: on each `X_s` (proper of dimension one over `κ(s)`), 0B5Y
(`isAmple_iff_forall_invertibleCurveDegree_reducedComponent_pos`) makes
`O(D)_s` ample, 0D2N makes `O(D)` relatively ample over a neighbourhood of
`s`, and quasi-compactness of `Spec 𝓞_K` with 0B5T(4) over the affine pieces
gives one bound; the vanishing then restricts to the fibres by 0EX3. -/
def StacksSerreVanishingFibres : Prop :=
  ∀ D E : RR.Divisor C,
    (∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥),
      0 < actualRRNativeRestrictionDegree C p hp (RR.divisorSheaf C hregular hdim D)
        (RR.divisorSheaf_locallyRankOne C hregular hdim D)) →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ s : ZBase K, s.asIdeal ≠ ⊥ →
      Subsingleton (fibreH C s (RR.divisorSheaf C hregular hdim (n • D + E)) 1)

/-- **Input (Stacks 0AYR, additivity over components): the degree of a
line bundle on a closed fibre is computed by χ.** For the fibre
`F_v = Σ a_c C_c` (`FaltingsHodgeFullFibreInput`),
`χ(X_v, O(D)_v) − χ(X_v, O_v) = Σ_c a_c deg(O(D)|_{C_c})`.
Source: `AlgebraicGeometry.invertibleCurveDegree` (Variety/Curve/Degree.lean,
Tag 0AYR: `deg L = χ(L) − χ(O)`), its additivity along the components of a
curve with multiplicities, and 0BS0/0BS1 (CurveIntersectionNumber/Basic.lean). -/
def StacksFibreDegreeChi : Prop :=
  ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (F : ArithCoh.Faltings.Hodge.FaltingsHodgeFullFibreInput C hregular hdim v)
    (s : ZBase K), s.asIdeal = v.asIdeal → ∀ D : RR.Divisor C,
    fibreChi C s (RR.divisorSheaf C hregular hdim D) -
        fibreChi C s (RR.divisorSheaf C hregular hdim 0) =
      ∑ c : F.components, (F.multiplicity c.1 : ℤ) * fibreDivisorDegree C hregular hdim F D c

/-! ## Consequences -/

/-- **Nakayama over the Dedekind domain `𝓞_K`.** A finitely generated
`𝓞_K`-module `H` with `H = 𝔭 H` for every nonzero prime `𝔭` is zero. -/
theorem subsingleton_of_le_prime_smul {H : Type*} [AddCommGroup H] [Module (𝓞 K) H]
    [Module.Finite (𝓞 K) H]
    (h : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsMaximal → (⊤ : Submodule (𝓞 K) H) ≤ 𝔭 • ⊤) :
    Subsingleton H := by
  classical
  by_contra hns
  rw [not_subsingleton_iff_nontrivial] at hns
  set I := Module.annihilator (𝓞 K) H with hI
  have hIne : I ≠ ⊤ := by
    intro htop
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    have h1 : (1 : 𝓞 K) ∈ I := htop ▸ Submodule.mem_top
    rw [hI, Module.mem_annihilator] at h1
    exact hx (by simpa using h1 x)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hIne
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
    (⊤ : Submodule (𝓞 K) H) (Module.Finite.fg_top) (h m hm)
  have hrI : r ∈ I := by
    rw [hI, Module.mem_annihilator]
    exact fun x => hr x Submodule.mem_top
  have : (1 : 𝓞 K) ∈ m := by
    have := m.sub_mem (hIm hrI) hr1
    simpa using this
  exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr this)

/-- **Zhang, proof of `1.5 ⇒ 1.3`, `H¹ = 0` from the fibres.** If
`H¹(X_s, O(E)_s) = 0` at every closed point `s`, then `H¹(X, O(E)) = 0`.
Inputs: finiteness over `𝓞_K` (0B5T(3)) and top-degree base change (0EX3).
This is Zhang's argument (`H¹` is finitely generated and divisible by every
prime), with Nakayama over `𝓞_K` in place of `subsingleton_of_prime_smul_surjective`. -/
theorem h1_vanishing_of_fibres
    (hFin : StacksProperCohomologyFinite C hregular hdim)
    (hBC : StacksTopDegreeBaseChange C hregular hdim) (E : RR.Divisor C)
    (hfib : ∀ s : ZBase K, s.asIdeal ≠ ⊥ →
      Subsingleton (fibreH C s (RR.divisorSheaf C hregular hdim E) 1)) :
    Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim E) 1) := by
  haveI := hFin E 1
  refine subsingleton_of_le_prime_smul (K := K) fun 𝔭 h𝔭 => ?_
  have hne : 𝔭 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔭
    (RingOfIntegers.not_isField K)
  exact hBC E ⟨𝔭, h𝔭.isPrime⟩ (hfib ⟨𝔭, h𝔭.isPrime⟩ hne)

/-- **Zhang, `1.5 ⇒ 1.3`, `H¹(X, L^{⊗ n} ⊗ M) = 0` for `n ≫ 0`**, for `L = O(D)`
of positive degree on every vertical component and any `M = O(E)`, from the
fibre inputs. -/
theorem h1_vanishing_of_fibrewise_positive
    (hFin : StacksProperCohomologyFinite C hregular hdim)
    (hBC : StacksTopDegreeBaseChange C hregular hdim)
    (hSerre : StacksSerreVanishingFibres C hregular hdim) (D E : RR.Divisor C)
    (hD : ∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥),
      0 < actualRRNativeRestrictionDegree C p hp (RR.divisorSheaf C hregular hdim D)
        (RR.divisorSheaf_locallyRankOne C hregular hdim D)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (n • D + E)) 1) := by
  obtain ⟨n₀, hn₀⟩ := hSerre D E hD
  exact ⟨n₀, fun n hn => h1_vanishing_of_fibres C hregular hdim hFin hBC _ (hn₀ n hn)⟩

/-- **χ of a fibre equals χ of the generic fibre** (constancy of the Euler
characteristic in the flat family, input 0BDJ): for every point `s`,
`χ(X_s, O(E)_s) = χ(X_η, O(E)_η)` where `η` is the generic point. -/
theorem fibreChi_eq_generic (hχ : StacksFibreEulerConstant C hregular hdim)
    (E : RR.Divisor C) (s : ZBase K) :
    fibreChi C s (RR.divisorSheaf C hregular hdim E) =
      fibreChi C (⟨⊥, Ideal.isPrime_bot⟩ : ZBase K) (RR.divisorSheaf C hregular hdim E) :=
  hχ E s _

end ArithCoh.Zhang
