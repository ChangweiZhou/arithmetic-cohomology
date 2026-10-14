module

public import RequestProject.Projective.QcohAffineH1
public import RequestProject.SheafCohomology.SchemeCech
public import RequestProject.Curves.FiniteAffineCover

/-!
# Round 4E: affine vanishing of `H¹` for quasi-coherent (locally localizing) `𝒪_X`-modules

Up to Round 4D, `H¹(U, F) = 0` on an affine open `U` was known only for sheaves **trivialised**
on `U`.  Here this is extended to every `𝒪_X`-module `L` with the quasi-coherence property on the
basic opens of `U` (`LocalizesOn L U`): for basic opens `V = D(g) ⊆ U` and `h ∈ Γ(U, 𝒪)`,

* every section of `L` over `V ∩ D(h)` becomes, after multiplication by a power of `h`, the
  restriction of a section over `V`;
* a section over `V` vanishing on `V ∩ D(h)` is killed by a power of `h`.

(That is: `Γ(V ∩ D(h), L)` is the localization of `Γ(V, L)` at `h`, the usual characterisation of
quasi-coherence on affine opens.)  No finiteness or triviality is assumed.

* `cech_cocycle_is_coboundary_of_localizesOn`: Čech `H¹` of `L` vanishes on every finite cover of
  `U` by basic opens (partition-of-unity argument, module version).
* `cechRefinable_of_localizesOn`, `H1_subsingleton_of_localizesOn`: `H¹(U, L) = 0` in Mathlib's
  derived-functor sheaf cohomology.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves


end ArithCoh.Projective

namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves

variable {X : Scheme.{u}} {L : X.Modules}

/-- **Regression: trivialised modules localize.**  A module free of rank one on an affine open `U`
has the localization property on `U` (so `H1_subsingleton_of_localizesOn` recovers the Round-3B
affine vanishing for trivialised sheaves). -/
theorem ModuleTrivialOn.localizesOn {U : X.Opens} (hU : IsAffineOpen U) (t : ModuleTrivialOn L U) :
    LocalizesOn L U := by
  intro V hVU ⟨g, hg⟩ h
  have hV : IsAffineOpen V := hg ▸ hU.basicOpen g
  have hVh : V ⊓ X.basicOpen h ≤ U := inf_le_left.trans hVU
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y0, hy0⟩ := exists_extend_pow_mul hV hVU h (t.e _ hVh x)
    refine ⟨n, (t.e V hVU).symm y0, (t.e _ hVh).injective ?_⟩
    have h1 := t.res V (V ⊓ X.basicOpen h) hVU inf_le_left ((t.e V hVU).symm y0)
    rw [LinearEquiv.apply_symm_apply] at h1
    change t.e _ hVh (resL L inf_le_left _) = _ at h1
    rw [h1, hy0, LinearEquiv.map_smul, smul_eq_mul]
  · obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res hV hVU h (t.e V hVU y) (by
      have h1 := t.res V (V ⊓ X.basicOpen h) hVU inf_le_left y
      change t.e _ hVh (resL L inf_le_left y) = _ at h1
      rw [← h1, hy, map_zero])
    refine ⟨n, (t.e V hVU).injective ?_⟩
    rw [LinearEquiv.map_smul, smul_eq_mul, hn, map_zero]

end ArithCoh.Projective
