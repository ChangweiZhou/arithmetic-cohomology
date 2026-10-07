module

public import RequestProject.PNSerreDuality.FiniteCechFiltration

/-! Finite cycle correction in the actual Cech coordinates. The consumer supplies
the projections and insertions of the genuine mapping cone, and its diagonal row
complexes. This lemma constructs the filtration and the boundary corrections. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex

namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R]

/-- The literal decreasing filtration obtained by killing lower Cech coordinates. -/
def serreFiniteCechLevel (K : CochainComplex (ModuleCat R) ℤ) (N : ℕ)
    (A : Fin (N + 1) → CochainComplex (ModuleCat R) ℤ)
    (π : ∀ p k, K.X k →ₗ[R] (A p).X k) (n : ℕ) (k : ℤ) :
    Submodule R (K.X k) where
  carrier := {x | ∀ p : Fin (N + 1), p.val < n → π p k x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy p hp
    rw [map_add, hx p hp, hy p hp, add_zero]
  smul_mem' := by
    intro r x hx p hp
    rw [map_smul, hx p hp, smul_zero]

/-- Finite diagonal row exactness gives acyclicity of the genuine total cone.
The triangularity premise is stated on the original differential after lower
coordinates vanish; no replacement differential is used. -/
theorem serreFiniteCech_acyclic
    (K : CochainComplex (ModuleCat R) ℤ) (N : ℕ)
    (A : Fin (N + 1) → CochainComplex (ModuleCat R) ℤ)
    (π : ∀ p k, K.X k →ₗ[R] (A p).X k)
    (ι : ∀ p k, (A p).X k →ₗ[R] K.X k)
    (hself : ∀ p k x, π p k (ι p k x) = x)
    (hother : ∀ p q, p ≠ q → ∀ k x, π p k (ι q k x) = 0)
    (hzero : ∀ k (x : K.X k), (∀ p, π p k x = 0) → x = 0)
    (hdiag : ∀ p k l (x : K.X k),
      (∀ j : Fin (N + 1), j.val < p.val → π j k x = 0) →
      π p l ((K.d k l).hom x) = ((A p).d k l).hom (π p k x))
    (hrows : ∀ p, (A p).Acyclic) : K.Acyclic := by
  apply ArithCoh.PNSerre.acyclic_of_finite_cech_filtration K N
    (serreFiniteCechLevel K N A π)
  · intro k
    ext x
    simp [serreFiniteCechLevel]
  · intro k
    ext x
    change (∀ p : Fin (N + 1), p.val < N + 1 → π p k x = 0) ↔ x = 0
    constructor
    · intro hx
      exact hzero k x (fun p => hx p p.isLt)
    · intro hx
      subst x
      simp
  · intro n hn k x hx hcycle
    let p : Fin (N + 1) := ⟨n, by omega⟩
    have hx' : ∀ j : Fin (N + 1), j.val < p.val → π j k x = 0 := hx
    have hrowcycle : ((A p).d k (k + 1)).hom (π p k x) = 0 := by
      rw [← hdiag p k (k + 1) x hx', hcycle, map_zero]
    have hexact := hrows p k
    rw [(A p).exactAt_iff' (k - 1) k (k + 1) (by simp) (by simp)] at hexact
    obtain ⟨y, hy⟩ := (CategoryTheory.ShortComplex.moduleCat_exact_iff _).1
      hexact (π p k x) hrowcycle
    change ((A p).d (k - 1) k).hom y = π p k x at hy
    refine ⟨ι p (k - 1) y, ?_⟩
    intro j hj
    change π j k (x - (K.d (k - 1) k).hom (ι p (k - 1) y)) = 0
    rw [map_sub]
    have hinj : ∀ t : Fin (N + 1), t.val < j.val →
        π t (k - 1) (ι p (k - 1) y) = 0 := by
      intro t ht
      apply hother t p
      intro htp
      have htv := congrArg Fin.val htp
      change t.val = n at htv
      omega
    rw [hdiag j (k - 1) k (ι p (k - 1) y) hinj]
    by_cases hjp : j = p
    · subst j
      rw [hself, hy, sub_self]
    · have hjn : j.val < n := by
        have hne : j.val ≠ n := by
          intro h
          apply hjp
          exact Fin.ext h
        omega
      rw [hx j hjn, hother j p hjp, map_zero, sub_self]

end ArithCoh.SerreLambda
