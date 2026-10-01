module

public import RequestProject.Arith.ConeDuality

/-!
# Principal endpoint: `ContChar (H^i(Cone(P → P_ℝ)[-1])) ≃ H^{2-i}(RHom(P, Dinv)[1])`

Let `R` be a commutative ring (the case of interest: `R = 𝓞_K`) and `d : P₀ → P₁` an `R`-linear
two-term complex.  The compact cone `Ccmp(P) = Cone(P• → P•_ℝ)[-1]` only uses the underlying
abelian groups (`d.restrictScalars ℤ`); the reversed complex `R•` is the codifferent-dual complex
`P₁† → P₀†`, `r ↦ -(r ∘ d)`, with `P† = Hom_R(P, Hom_ℤ(R, ℤ))`.

`compactCone_pontryagin_duality_h0/h1/h2` are explicit group isomorphisms; the combined statement
is `compactCone_pontryagin_duality`.  Hypotheses (exactly those used):
* degree 0: `P₀` torsion-free as an abelian group;
* degree 1: `P₁` finitely generated and free as an abelian group;
* degree 2: none.
The topologies on `P₀, P₁` are arbitrary (in the compact cone they are the discrete ones).

For a ring `R` which is finite free over `ℤ` (e.g. `𝓞_K`) every finitely generated projective
`R`-module is finite free over `ℤ` (`free_int_of_projective`), so the theorem applies to two-term
complexes of finite projective `𝓞_K`-modules.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

/-- A finitely generated projective module over a ring which is finite free over `ℤ` (e.g. `𝓞_K`)
is a finitely generated free abelian group. -/
theorem free_int_of_projective (R P : Type*) [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R]
    [AddCommGroup P] [Module R P] [Module.Projective R P] [Module.Finite R P] :
    Module.Free ℤ P ∧ Module.Finite ℤ P := by
  haveI : Module.Finite ℤ P := Module.Finite.trans R P
  haveI : Module.Flat ℤ P := Module.Flat.trans ℤ R P
  haveI : Module.IsTorsionFree ℤ P := by
    rw [Submodule.isTorsionFree_iff_torsion_eq_bot, ← IsDedekindDomain.flat_iff_torsion_eq_bot]
    infer_instance
  exact ⟨Module.free_of_finite_type_torsion_free', inferInstance⟩

variable (R : Type*) [CommRing R]
variable {P0 P1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [Module R P0] [Module R P1]
  (d : P0 →ₗ[R] P1)

/-- **AC8, degree 2 (codifferent form).** `ContChar (H²_cmp(P)) ≃+ H⁰(R•) = ker (r ↦ -(r ∘ d))`,
for an arbitrary `R`-linear two-term complex. -/
def compactCone_pontryagin_duality_h2 :
    ContChar (H2cmp (d.restrictScalars ℤ)) ≃+ RevH0 R d :=
  (h2_duality _).trans (revH0_equiv_zModel R d).symm

/-- Explicit form: the codifferent functional `r ∈ H⁰(R•)` gives the character
`[y] ↦ (r(·)(1))_ℝ(y) mod ℤ` of `H²_cmp`. -/
lemma compactCone_pontryagin_duality_h2_symm_apply (r : RevH0 R d)
    (y : TensorProduct ℤ ℝ P1) :
    (compactCone_pontryagin_duality_h2 R d).symm r (Submodule.Quotient.mk y) =
      ((realExt (codifferentDualEquiv r.1) y : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- **AC8, degree 1 (codifferent form, including torsion).** For `P₁` finitely generated free
over `ℤ`, `ContChar (H¹_cmp(P)) ≃+ H¹(R•) = P₀† / {r ∘ d}`. -/
def compactCone_pontryagin_duality_h1 [TopologicalSpace P1] [Module.Free ℤ P1]
    [Module.Finite ℤ P1] :
    ContChar (H1cmp (d.restrictScalars ℤ)) ≃+ RevH1 R d :=
  (h1_duality _).trans (revH1_equiv_zModel R d).symm

/-- Explicit form: the class of `s ∈ P₀†` gives the character `[(q, x)] ↦ (s(·)(1))_ℝ(x) mod ℤ`
of `H¹_cmp`. -/
lemma compactCone_pontryagin_duality_h1_symm_apply [TopologicalSpace P1] [Module.Free ℤ P1]
    [Module.Finite ℤ P1] (s : CodifferentDual ℤ R P0) (z : Z1cmp (d.restrictScalars ℤ)) :
    (compactCone_pontryagin_duality_h1 R d).symm (Submodule.Quotient.mk s)
        (Submodule.Quotient.mk z) =
      ((realExt (codifferentDualEquiv s) z.1.2 : ℝ) : AddCircle (1 : ℝ)) := rfl

/-- **AC8, degree 0.** For `P₀` torsion-free, `ContChar (H⁰_cmp(P)) ≃+ H²(R•) = 0`. -/
def compactCone_pontryagin_duality_h0 [TopologicalSpace P0] [Module.IsTorsionFree ℤ P0] :
    ContChar (H0cmp (d.restrictScalars ℤ)) ≃+ RevH2 :=
  h0_duality _

/-- **AC8 (principal endpoint).** For an `R`-linear two-term complex `P• = [P₀ --d--> P₁]` whose
terms are finitely generated free abelian groups (e.g. finite projective `𝓞_K`-modules, see
`free_int_of_projective`), and for the compact cone `Ccmp(P) = Cone(P• → P•_ℝ)[-1]` and the reversed
codifferent-dual complex `R• = RHom(P•, Dinv)[1]`:

  `ContChar (H^i_cmp(P)) ≃+ H^{2-i}(R•)`   for `i = 0, 1, 2`.

The three isomorphisms are the explicit maps `compactCone_pontryagin_duality_h0/h1/h2`, induced by
the chain-level character pairing. -/
theorem compactCone_pontryagin_duality [TopologicalSpace P0] [TopologicalSpace P1]
    [Module.Free ℤ P0] [Module.Free ℤ P1] [Module.Finite ℤ P1] :
    Nonempty (ContChar (H0cmp (d.restrictScalars ℤ)) ≃+ RevH2) ∧
    Nonempty (ContChar (H1cmp (d.restrictScalars ℤ)) ≃+ RevH1 R d) ∧
    Nonempty (ContChar (H2cmp (d.restrictScalars ℤ)) ≃+ RevH0 R d) :=
  ⟨⟨compactCone_pontryagin_duality_h0 R d⟩, ⟨compactCone_pontryagin_duality_h1 R d⟩,
    ⟨compactCone_pontryagin_duality_h2 R d⟩⟩

end ArithCoh
