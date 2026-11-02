module

public import RequestProject.PNSerreDuality.GradedComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Short exact sequences of complexes of modules and their shifted duals

* `shortExact_of_degreewise`: a sequence of cochain complexes of modules is short exact as soon as
  it is so in each degree (injective, surjective, kernel = image);
* `dualCx_shortExact`: the shifted linear dual of a degreewise split short exact sequence is
  short exact (in the reversed direction).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ArithCoh.PNSerre

universe u

variable {R : Type u} [CommRing R]

/-- **Degreewise criterion for short exactness.** -/
lemma shortExact_of_degreewise {A B C : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B)
    (g : B ⟶ C) (hfg : f ≫ g = 0)
    (hinj : ∀ k, Function.Injective (f.f k).hom) (hsurj : ∀ k, Function.Surjective (g.f k).hom)
    (hex : ∀ k (x : B.X k), (g.f k).hom x = 0 → ∃ y, (f.f k).hom y = x) :
    (ShortComplex.mk f g hfg).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun k =>
    ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff _).2 (hex k))
      ((ModuleCat.mono_iff_injective _).2 (hinj k)) ((ModuleCat.epi_iff_surjective _).2 (hsurj k))

lemma dualCxMap_zero {K L : CochainComplex (ModuleCat.{u} R) ℤ} (N : ℤ) :
    dualCxMap (N := N) (0 : K ⟶ L) = 0 := by
  ext k φ x
  change φ 0 = 0
  exact map_zero φ

/-- **The shifted dual of a degreewise split short exact sequence is short exact.** -/
lemma dualCx_shortExact {A B C : CochainComplex (ModuleCat.{u} R) ℤ} (f : A ⟶ B) (g : B ⟶ C)
    (hfg : f ≫ g = 0) (N : ℤ)
    (s : ∀ k, C.X k →ₗ[R] B.X k) (r : ∀ k, B.X k →ₗ[R] A.X k)
    (hgs : ∀ k x, (g.f k).hom (s k x) = x) (hrf : ∀ k x, r k ((f.f k).hom x) = x)
    (hsum : ∀ k x, (f.f k).hom (r k x) + s k ((g.f k).hom x) = x) :
    (ShortComplex.mk (dualCxMap (N := N) g) (dualCxMap (N := N) f)
      (by rw [← dualCxMap_comp, hfg, dualCxMap_zero])).ShortExact := by
  refine shortExact_of_degreewise _ _ _ (fun k => ?_) (fun k => ?_) (fun k => ?_)
  · intro φ ψ h
    apply LinearMap.ext
    intro x
    have := congrArg (fun χ : Module.Dual R (B.X (N - k)) => χ (s (N - k) x)) h
    change φ ((g.f (N - k)).hom (s (N - k) x)) = ψ ((g.f (N - k)).hom (s (N - k) x)) at this
    rwa [hgs] at this
  · intro φ
    refine ⟨(φ : Module.Dual R (A.X (N - k))).comp (r (N - k)), ?_⟩
    apply LinearMap.ext
    intro x
    change φ (r (N - k) ((f.f (N - k)).hom x)) = φ x
    rw [hrf]
  · intro φ hφ
    refine ⟨(φ : Module.Dual R (B.X (N - k))).comp (s (N - k)), ?_⟩
    apply LinearMap.ext
    intro x
    change φ (s (N - k) ((g.f (N - k)).hom x)) = φ x
    have h0 : φ ((f.f (N - k)).hom (r (N - k) x)) = 0 := by
      have := congrArg (fun χ : Module.Dual R (A.X (N - k)) => χ (r (N - k) x)) hφ
      exact this
    conv_rhs => rw [← hsum (N - k) x]
    rw [map_add, h0, zero_add]

end ArithCoh.PNSerre
