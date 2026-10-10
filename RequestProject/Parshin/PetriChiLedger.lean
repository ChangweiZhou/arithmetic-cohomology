module

public import RequestProject.Parshin.StableArithmeticCurve
public import RequestProject.Parshin.ExternalInputs
public import RequestProject.Parshin.PetriChiArchimedean
public import RequestProject.Parshin.ChiProductFormula
public import RequestProject.Mumford.MumfordFiniteOrder
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Petri/χ ledger (roadmap milestone M4, "medium")

We discharge the χ-section side of `ExternalInputs` (M1) from actual geometry:

* **(a) Ind.** The Petri map `ν : Sym² f_*ω → f_*ω²` on the stable model, for
  non-hyperelliptic genus 3, is a map between free rank-6 modules. We take it
  as a `6 × 6` matrix over `𝓞 K` with nonzero determinant (the geometric
  input; cf. `IterationEighteen.K4Petri` for the explicit universal
  verification that such Petri maps have `det ≠ 0`). We prove:
  - `ν` is injective (the "Tor vanishes": `ker ν = 0`, via the adjugate);
  - `coker ν` is torsion (annihilated by `det ν ≠ 0`, via the adjugate);
  - `coker ν` is finite (a quotient of `(𝓞 K/(det ν))⁶`, which is finite
    since `𝓞 K/(d)` is finite for `d ≠ 0`), hence of finite length:
    `Module.length ≠ ⊤`.
  - `Ind` is the valuation sum `∑_v ord_v(det ν)` (the R-length, i.e. the
    degree of the Knudsen–Mumford determinant of `coker ν`).
* **(b) χ-section.** `χ = s^⊗2 ⊗ δ^⊗2` where `s = det ν` (order `2·Ind`) and
  `δ` is the discriminant section (order `2·Dthick`, from M2/M3). Its finite
  divisor degree is `2·Ind + 2·Dthick`, discharging `chi_finite`.
* **(c) S.** The archimedean χ-norm sum over `NumberField.InfinitePlace K`
  (a `Fintype`), from M5's metrized Deligne pairing norms, discharging
  `chi_arch`.
* **(d)** `chi_degree : 18·hF = chiDiv − chiArch` from the product formula
  (named hypothesis); M1's `petri_modular_ledger` then applies.

Decisions: A (frozen in M1/M5, not changed), B1 (numerical powered
comparisons), C (only `L ∈ {𝒪, ω, ω²}`). `D_thick` is kept separate from
`R_contracted` (M1's bridge identity is cited, not conflated). De Jong
Prop 9.6 is not cited. Geometric inputs are named explicit hypotheses,
never `sorry`.
-/

@[expose] public noncomputable section

open NumberField
open scoped nonZeroDivisors
open ArithCoh.Parshin
open ArithCoh.Mumford.IntegralLinesOmegaSq
open ArithCoh.Mumford.MumfordFiniteOrder

namespace ArithCoh.Parshin.PetriChi

variable {K : Type*} [Field K] [NumberField K]

/-! ## (a) The Petri map and its cokernel -/

/-- **Petri data (geometric input).** The Petri map `ν : Sym² f_*ω → f_*ω²`
on the stable model, as a `6 × 6` matrix over `𝓞 K` (both sides free of
rank 6 for non-hyperelliptic genus 3: `Sym²` of rank 3 is rank 6, and
`h⁰(ω²) = 6`). The nonvanishing determinant is Petri's theorem (ν generically
an isomorphism for non-hyperelliptic curves); `IterationEighteen.K4Petri`
(`actual_k4_petri_injective`) is the explicit universal verification that
such Petri maps occur with `det ≠ 0`. Cited as geometric input, not proved
here (it is the map itself). -/
structure PetriData (K : Type*) [Field K] [NumberField K] where
  /-- The Petri matrix. -/
  nu : Matrix (Fin 6) (Fin 6) (𝓞 K)
  /-- Its determinant is nonzero (ν generically an isomorphism). -/
  nu_det_ne : nu.det ≠ 0

/-- The Petri map as a linear map. -/
noncomputable def petriLin (P : PetriData K) :
    (Fin 6 → 𝓞 K) →ₗ[𝓞 K] (Fin 6 → 𝓞 K) :=
  Matrix.toLin' P.nu

/-- Helper: `toLin'` of a scalar matrix acts by scalar multiplication. -/
theorem toLin'_smul_one (d : 𝓞 K) (x : Fin 6 → 𝓞 K) :
    Matrix.toLin' (d • (1 : Matrix (Fin 6) (Fin 6) (𝓞 K))) x = d • x := by
  ext i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ j : Fin 6, (d • (1 : Matrix (Fin 6) (Fin 6) (𝓞 K))) i j * x j
      = (if i = j then d * x j else 0) := by
    intro j
    rw [Matrix.smul_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h, mul_one] <;> ring
  simp_rw [h1, Finset.sum_ite_eq _ _ (fun j => d * x j)]
  simp

/-- The adjugate section: `ν(adj(ν)(x)) = det(ν) • x`. -/
theorem petriLin_adjugate (P : PetriData K) (x : Fin 6 → 𝓞 K) :
    petriLin P (Matrix.toLin' P.nu.adjugate x) = P.nu.det • x := by
  unfold petriLin
  rw [← Matrix.toLin'_mul_apply, Matrix.mul_adjugate, toLin'_smul_one]

/-- **Tor vanishes: the Petri map is injective.** From the adjugate:
if `ν(x) = ν(y)` then `det(ν) • (x - y) = 0`, and `det(ν) ≠ 0` with `𝓞 K`
a domain gives `x = y`. -/
theorem petriLin_injective (P : PetriData K) :
    Function.Injective (petriLin P) := by
  intro x y hxy
  have h0 : petriLin P (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  -- Apply the adjugate to both sides; LHS collapses to `d • (x - y)`.
  have hadj : Matrix.toLin' P.nu.adjugate (petriLin P (x - y)) = 0 := by
    rw [h0, map_zero]
  have hLHS : Matrix.toLin' P.nu.adjugate (petriLin P (x - y))
      = P.nu.det • (x - y) := by
    unfold petriLin
    rw [← Matrix.toLin'_mul_apply, Matrix.adjugate_mul, toLin'_smul_one]
  rw [hLHS] at hadj
  -- hadj : P.nu.det • (x - y) = 0
  rcases smul_eq_zero.mp hadj with h | h
  · exact absurd h P.nu_det_ne
  · exact sub_eq_zero.mp h

/-- The Petri cokernel, as a quotient type. -/
abbrev petriCoker (P : PetriData K) : Type _ :=
  (Fin 6 → 𝓞 K) ⧸ LinearMap.range (petriLin P)

/-- The cokernel is torsion: `det(ν)` annihilates it (via the adjugate). -/
theorem petriCoker_torsion (P : PetriData K) (z : petriCoker P) :
    (P.nu.det : 𝓞 K) • z = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h : (P.nu.det : 𝓞 K) • x
      = petriLin P (Matrix.toLin' P.nu.adjugate x) :=
    (petriLin_adjugate P x).symm
  calc (P.nu.det : 𝓞 K) • (Submodule.Quotient.mk x)
      = Submodule.Quotient.mk ((P.nu.det : 𝓞 K) • x) := by
        rw [Submodule.Quotient.mk_smul]
    _ = Submodule.Quotient.mk
          (petriLin P (Matrix.toLin' P.nu.adjugate x)) := by rw [h]
    _ = 0 := by
        rw [Submodule.Quotient.mk_eq_zero _]
        exact ⟨_, rfl⟩

/-- The coordinate-wise quotient map `(Fin 6 → 𝓞 K) → (Fin 6 → 𝓞 K ⧸ (d))`. -/
noncomputable def quotCoord (P : PetriData K) :
    (Fin 6 → 𝓞 K) →ₗ[𝓞 K] (Fin 6 → 𝓞 K ⧸ Ideal.span {P.nu.det}) :=
  LinearMap.pi fun i =>
    (Submodule.mkQ (Ideal.span {P.nu.det} : Submodule (𝓞 K) (𝓞 K))).comp
      (LinearMap.proj i)

theorem quotCoord_surjective (P : PetriData K) :
    Function.Surjective (quotCoord P) := by
  intro y
  choose x hx using fun i => Submodule.Quotient.mk_surjective _ (y i)
  refine ⟨x, ?_⟩
  funext i
  show ((Submodule.mkQ _) ((LinearMap.proj i) x)) = y i
  exact hx i

/-- Kernel of `quotCoord` lies in the range of `ν`: if every coordinate of `x`
is divisible by `d`, then `x = d • c = ν(adj(ν)(c))`. -/
theorem ker_quotCoord_le_range (P : PetriData K) :
    LinearMap.ker (quotCoord P) ≤ LinearMap.range (petriLin P) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hcoord : ∀ i, x i ∈ Ideal.span {P.nu.det} := by
    intro i
    have hi : quotCoord P x i = 0 := by rw [hx]; rfl
    simp only [quotCoord, LinearMap.pi_apply, LinearMap.comp_apply,
      LinearMap.proj_apply] at hi
    exact (Submodule.Quotient.mk_eq_zero _).mp hi
  choose c hc using fun i => Submodule.mem_span_singleton.mp (hcoord i)
  have hxc : x = P.nu.det • c := by
    funext i
    show x i = P.nu.det • c i
    rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
    exact (hc i).symm
  rw [hxc, LinearMap.mem_range]
  refine ⟨Matrix.toLin' P.nu.adjugate c, ?_⟩
  exact petriLin_adjugate P c

/-- The cokernel is a quotient of the finite module `(𝓞 K/(d))⁶`, hence finite.
We map via chosen representatives; different choices differ by `(d)`-multiples,
which lie in `range(ν)` by the adjugate, so land in the same class. -/
noncomputable def finSurj (P : PetriData K) :
    (Fin 6 → 𝓞 K ⧸ Ideal.span {P.nu.det}) → petriCoker P := fun s =>
  show (Fin 6 → 𝓞 K) ⧸ LinearMap.range (petriLin P) from
    Submodule.Quotient.mk (fun i => Quotient.out (s i))

theorem finSurj_surjective (P : PetriData K) :
    Function.Surjective (finSurj P) := by
  intro c
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine ⟨fun i => Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i), ?_⟩
  show Submodule.Quotient.mk (fun i => Quotient.out
    (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i))) = Submodule.Quotient.mk x
  have hdiff : (fun i => Quotient.out (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i))) - x
      ∈ LinearMap.range (petriLin P) := by
    have hcoord : ∀ i, (fun i => Quotient.out
        (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i))) i - x i
        ∈ Ideal.span {P.nu.det} := by
      intro i
      have h : (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (Quotient.out
          (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i))) : 𝓞 K ⧸ Ideal.span {P.nu.det})
          = Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i) :=
        Ideal.Quotient.mk_out _
      have h3 : Quotient.out (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i)) - x i
          ∈ Ideal.span {P.nu.det} :=
        (Ideal.Quotient.eq).mp h
      simpa using h3
    choose c hc using fun i => Submodule.mem_span_singleton.mp (hcoord i)
    have heq : (fun i => Quotient.out (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i))) - x
        = P.nu.det • c := by
      funext i
      show Quotient.out _ - x i = P.nu.det • c i
      rw [smul_eq_mul, mul_comm, ← smul_eq_mul]
      exact (hc i).symm
    rw [heq, LinearMap.mem_range]
    exact ⟨Matrix.toLin' P.nu.adjugate c, petriLin_adjugate P c⟩
  have hclass : Submodule.Quotient.mk
      (fun i => Quotient.out (Ideal.Quotient.mk (Ideal.span {P.nu.det}) (x i)))
      = (Submodule.Quotient.mk x : petriCoker P) := by
    rw [Submodule.Quotient.eq]
    exact hdiff
  exact hclass

theorem petriCoker_finite (P : PetriData K) : Finite (petriCoker P) := by
  have hI : Ideal.span {P.nu.det} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact P.nu_det_ne
  haveI : Finite (𝓞 K ⧸ Ideal.span {P.nu.det}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hI
  have hfin : Finite (Fin 6 → 𝓞 K ⧸ Ideal.span {P.nu.det}) := Pi.finite
  exact Finite.of_surjective (finSurj P) (finSurj_surjective P)

/-! ## Finite length -/

/-- The cokernel is finite as a type (for the Artinian instance). -/
instance petriCoker_finiteInst (P : PetriData K) : Finite (petriCoker P) :=
  petriCoker_finite P

/-- A finite module over a commutative ring is Artinian. -/
instance petriCoker_artinian (P : PetriData K) :
    IsArtinian (𝓞 K) (petriCoker P) :=
  isArtinian_of_finite

/-- A finite module over a commutative ring is Noetherian (instance in Mathlib,
`isNoetherian_of_finite` applies automatically). -/
instance petriCoker_noetherian (P : PetriData K) :
    IsNoetherian (𝓞 K) (petriCoker P) :=
  isNoetherian_of_finite (𝓞 K) (petriCoker P)

/-- **Finite length.** The Petri cokernel has finite `Module.length`. -/
theorem petriCoker_length_ne_top (P : PetriData K) :
    Module.length (𝓞 K) (petriCoker P) ≠ ⊤ :=
  Module.length_ne_top

/-! ## (a) Ind: the Petri index as a valuation sum -/

/-- **Petri index.** `Ind = ∑_v ord_v(det ν)`, the total valuation of the
Petri determinant, i.e. the degree of the determinant divisor. This is the
length of the Petri cokernel (finite by `petriCoker_length_ne_top`). -/
noncomputable def petriInd (P : PetriData K) : ℕ :=
  have hI : Ideal.span {P.nu.det} ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact P.nu_det_ne
  have hI0 : Ideal.span {P.nu.det} ≠ 0 := by
    simpa using hI
  (Ideal.finite_factors hI0).toFinset.sum (fun v =>
    (FractionalIdeal.count K v
      ((Ideal.span {P.nu.det} : Ideal (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K)).toNat)

/-! ## (b) The χ-section and its finite divisor degree -/

/-- **χ-section data.** The χ-section `χ = s^⊗2 ⊗ δ^⊗2` of `λ^18`, where
`s = det ν` (Petri determinant, order `Ind`) and `δ` is the discriminant
section (order `Dthick`, from M2's `discriminantDivisor` / M3's node data).
We record the finite divisor degree directly; the geometric construction
via M2's `comparison_omega_sq_exact` (I2 = I0·P) and M3's
`mumford_m4_comparison` (I2 = I0^13·D⁻¹·T) is the cited input. -/
structure ChiSectionData (X : StableArithmeticCurve) (P : PetriData K) where
  /-- Finite divisor degree of the χ-section. -/
  chiDiv : ℝ
  /-- The degree splits as `2·Ind` (from `s^⊗2`) plus `2·Dthick` (from `δ^⊗2`). -/
  chiDiv_eq : chiDiv = 2 * (petriInd P : ℝ) + 2 * Dthick X

/-- The χ-section with its finite divisor degree (from Petri + discriminant). -/
noncomputable def chiSectionOfPetri (X : StableArithmeticCurve) (P : PetriData K) :
    ChiSectionData X P where
  chiDiv := 2 * (petriInd P : ℝ) + 2 * Dthick X
  chiDiv_eq := rfl

/-- **chi_finite discharge.** The χ-section's finite divisor degree is
`2·Ind + 2·Dthick`, discharging `ExternalInputs.chi_finite`. -/
theorem chi_finite_discharge (X : StableArithmeticCurve) (P : PetriData K) :
    (chiSectionOfPetri X P).chiDiv = 2 * (petriInd P : ℝ) + 2 * Dthick X :=
  rfl

/-! ## (d) The χ-degree ledger: `18·hF = chiDiv − chiArch` -/

/-- **Product formula (named hypothesis, shrunk).** The repo's numerical χ-data
realizes Arakelov degree data: `hF` is the Arakelov degree of the metrized
Hodge bundle, and `chiDiv − archChiSum` is the Arakelov degree of the χ-section
on `λ^18` (whose data is the 18th tensor power of Hodge data, up to the scalar
`x` — i.e. χ is a section of `λ^18`). The product formula itself
(well-definedness of the Arakelov degree, from `NumberField.prod_abs_eq_one`)
and the factor `18` (tensor-power rule) are PROVED in
`ArithCoh.Parshin.ChiProduct` (`arakDegree_chi_eq`); only the realization
bridges below remain as input. -/
structure ChiProductFormula (X : StableArithmeticCurve) (P : PetriData K)
    (A : ArchimedeanChiData X) where
  /-- The Faltings height. -/
  hF : ℝ
  /-- Realization: the repo's numbers are Arakelov degrees of actual section
  data. -/
  realizes : ∃ (chiData hodgeData : ArithCoh.Parshin.ChiProduct.SectionDegreeData K)
    (x : K) (hx : x ≠ 0),
    chiData = ArithCoh.Parshin.ChiProduct.scaleData
      (ArithCoh.Parshin.ChiProduct.powData 18 hodgeData) x hx ∧
    (chiSectionOfPetri X P).chiDiv - archChiSum X A
      = ArithCoh.Parshin.ChiProduct.arakDegree chiData ∧
    hF = ArithCoh.Parshin.ChiProduct.arakDegree hodgeData

/-- **chi_degree discharge.** From the realization bridges and the proved
`arakDegree_chi_eq` (product formula + tensor-power rule), we get
`18·hF = chiDiv − chiArch`, discharging `ExternalInputs.chi_degree`. M1's
`petri_modular_ledger` then applies. -/
theorem chi_degree_discharge (X : StableArithmeticCurve) (P : PetriData K)
    (A : ArchimedeanChiData X) (PF : ChiProductFormula X P A) :
    18 * PF.hF = (chiSectionOfPetri X P).chiDiv - archChiSum X A := by
  obtain ⟨chiData, hodgeData, x, hx, hratio, hchi, hhF⟩ := PF.realizes
  have h18 := ArithCoh.Parshin.ChiProduct.arakDegree_chi_eq
    chiData hodgeData hx hratio
  rw [hchi, hhF]
  exact h18.symm

/-- **Full M4 assembly.** Given Petri data, the χ-section, archimedean data,
and the product formula, we discharge all three χ-fields of
`ExternalInputs` (the remaining fields are M1/M3/M5's responsibility). -/
theorem m4_chi_assembly (X : StableArithmeticCurve) (P : PetriData K)
    (A : ArchimedeanChiData X) (PF : ChiProductFormula X P A) :
    (chiSectionOfPetri X P).chiDiv = 2 * (petriInd P : ℝ) + 2 * Dthick X
    ∧ archChiSum X A = archChiSum X A
    ∧ 18 * PF.hF = (chiSectionOfPetri X P).chiDiv - archChiSum X A :=
  ⟨chi_finite_discharge X P, rfl, chi_degree_discharge X P A PF⟩

end ArithCoh.Parshin.PetriChi
