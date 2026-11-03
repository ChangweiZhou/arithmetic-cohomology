import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties

/-! # M5b-CPU (4): primes of an affine open in a one-dimensional generic fibre (worker wF3)

* `frrCPU_two_le_topologicalKrullDim`: three distinct points `a ⤳ b ⤳ c` of a `T0` space give
  dimension `≥ 2`.
* **`frrCPU_fibre_prime_eq`**: `f : X ⟶ Spec R` (`R` a domain), `V ⊆ X` affine with structure map
  `c : R → Γ(X, V)` (`Spec c = (V → X → Spec R)`), and `dim f⁻¹(⊥) ≤ 1`. For primes
  `p₀ < p ≤ q` of `Γ(X, V)` with `c⁻¹ q = 0`, `q = p`.
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

namespace ArithCoh.Deligne.FRR

section Chain
variable {α : Type*} [TopologicalSpace α] [T0Space α]

/-- The closure of a point as an irreducible closed set. -/
def frrCPUPointClosure (x : α) : IrreducibleCloseds α :=
  ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem frrCPUPointClosure_lt {x y : α} (h : x ⤳ y) (hne : x ≠ y) :
    frrCPUPointClosure y < frrCPUPointClosure x := by
  refine lt_of_le_of_ne (specializes_iff_closure_subset.mp h) fun heq => hne ?_
  have h' : y ⤳ x := by
    rw [specializes_iff_closure_subset]
    exact (congrArg (fun Z : IrreducibleCloseds α => (Z : Set α)) heq).symm.le
  exact (h.antisymm h').eq

/-- A strict chain of three points gives topological dimension at least `2`. -/
theorem frrCPU_two_le_topologicalKrullDim {a b c : α} (hab : a ⤳ b) (hbc : b ⤳ c) (h1 : a ≠ b)
    (h2 : b ≠ c) : (2 : WithBot ℕ∞) ≤ topologicalKrullDim α := by
  let l : List (IrreducibleCloseds α) :=
    [frrCPUPointClosure c, frrCPUPointClosure b, frrCPUPointClosure a]
  have hl : l.IsChain (· < ·) := by
    simp only [l, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨frrCPUPointClosure_lt hbc h2, frrCPUPointClosure_lt hab h1⟩
  have := Order.LTSeries.length_le_krullDim (RelSeries.fromListIsChain l (by simp [l]) hl)
  exact this

end Chain

section Fibre
universe u
variable {R : Type u} [CommRing R] [IsDomain R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The generic point `⊥` of `Spec R`. -/
abbrev frrCPUBot : Spec (CommRingCat.of R) := ⟨⊥, Ideal.isPrime_bot⟩

/-- **Primes of an affine open over `⊥` in a fibre of dimension `≤ 1`.** -/
theorem frrCPU_fibre_prime_eq (hfib : topologicalKrullDim (f.fiber frrCPUBot) ≤ 1)
    {V : X.Opens} (hV : IsAffineOpen V) (c : R →+* Γ(X, V))
    (hc : Spec.map (CommRingCat.ofHom c) = hV.fromSpec ≫ f)
    (p₀ p q : Ideal Γ(X, V)) [p₀.IsPrime] [p.IsPrime] [q.IsPrime] (h₀ : p₀ < p) (hpq : p ≤ q)
    (hq : q.comap c = ⊥) : q = p := by
  by_contra hne
  have hpt : ∀ (I : Ideal Γ(X, V)) [I.IsPrime], I ≤ q →
      f (hV.fromSpec (⟨I, inferInstance⟩ : PrimeSpectrum Γ(X, V))) = frrCPUBot := by
    intro I _ hI
    rw [← Scheme.Hom.comp_apply, ← hc, Spec.map_apply]
    apply PrimeSpectrum.ext
    change I.comap c = ⊥
    exact le_bot_iff.mp (hq ▸ Ideal.comap_mono hI)
  have hsp : ∀ (I J : Ideal Γ(X, V)) [I.IsPrime] [J.IsPrime], I ≤ J →
      hV.fromSpec (⟨I, inferInstance⟩ : PrimeSpectrum Γ(X, V)) ⤳ hV.fromSpec ⟨J, inferInstance⟩ :=
    fun I J _ _ hIJ =>
      ((PrimeSpectrum.le_iff_specializes ⟨I, inferInstance⟩ ⟨J, inferInstance⟩).mp hIJ).map
        hV.fromSpec.continuous
  have hne' : ∀ (I J : Ideal Γ(X, V)) [I.IsPrime] [J.IsPrime], I ≠ J →
      hV.fromSpec (⟨I, inferInstance⟩ : PrimeSpectrum Γ(X, V)) ≠ hV.fromSpec ⟨J, inferInstance⟩ :=
    fun I J _ _ hIJ h => hIJ (congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h))
  have h2 := frrCPU_two_le_topologicalKrullDim (α := f ⁻¹' {frrCPUBot (R := R)})
    (a := ⟨_, hpt p₀ (h₀.le.trans hpq)⟩) (b := ⟨_, hpt p hpq⟩) (c := ⟨_, hpt q le_rfl⟩)
    (subtype_specializes_iff _ _ |>.mpr (hsp _ _ h₀.le))
    (subtype_specializes_iff _ _ |>.mpr (hsp _ _ hpq))
    (fun h => hne' _ _ h₀.ne (Subtype.mk.inj h))
    (fun h => hne' _ _ (Ne.symm hne) (Subtype.mk.inj h))
  rw [← IsHomeomorph.topologicalKrullDim_eq _ (f.fiberHomeo _).isHomeomorph] at h2
  exact absurd (h2.trans hfib) (by decide)

end Fibre

end ArithCoh.Deligne.FRR
