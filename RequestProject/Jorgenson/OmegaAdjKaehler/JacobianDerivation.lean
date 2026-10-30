import RequestProject.Archimedean.AlternatingMatrixAction
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The Jacobian derivation of a family of equations (pure algebra)

For a derivation `d : R → M`, equations `f : Fin c → R`, `c + 1 = N`, and an `R`-linear
"volume" `vol : ⋀^N M → R`, the map

  `jacobianDerivation d f vol r = vol (d r ∧ d f₀ ∧ ⋯ ∧ d f_{c-1})`

is a derivation of `R`. It kills every equation, preserves the ideal they generate, and
under a change of equations `f = A f'` it changes by `det A` modulo that ideal
(`jacobianDerivation_matrix`). This is the adjunction derivation: on the quotient by the
equations it is `η ↦ (ν ⊗ vol)(η)` for the normal-determinant frame `ν` dual to `∧ f`.
-/

noncomputable section

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {k R M : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {c N : ℕ} (hc : c + 1 = N)

/-- `ιMulti` on `Fin (c+1)`, through the fixed identification `Fin (c+1) = Fin N`. -/
def wedgeAlt : M [⋀^Fin (c + 1)]→ₗ[R] ExteriorAlgebra.exteriorPower R N M :=
  (exteriorPower.ιMulti R N).domDomCongr (finCongr hc.symm)

theorem wedgeAlt_apply (v : Fin (c + 1) → M) :
    wedgeAlt hc v = exteriorPower.ιMulti R N (fun i => v (finCongr hc.symm i)) := rfl

variable (d : Derivation k R M) (f : Fin c → R)
  (vol : ExteriorAlgebra.exteriorPower R N M →ₗ[R] R)

/-- `d r ∧ d f₀ ∧ ⋯ ∧ d f_{c-1}`. -/
def jacobianWedge (r : R) : ExteriorAlgebra.exteriorPower R N M :=
  (wedgeAlt hc).curryLeft (d r) (fun i => d (f i))

theorem jacobianWedge_add (r s : R) :
    jacobianWedge hc d f (r + s) = jacobianWedge hc d f r + jacobianWedge hc d f s := by
  simp only [jacobianWedge, map_add, AlternatingMap.add_apply]

/-- The Jacobian derivation. -/
def jacobianDerivation : Derivation k R R :=
  Derivation.mk'
    { toFun := fun r => vol (jacobianWedge hc d f r)
      map_add' := fun r s => by rw [jacobianWedge_add, map_add]
      map_smul' := fun t r => by
        rw [RingHom.id_apply, jacobianWedge, d.map_smul, ← algebraMap_smul R t (d r), map_smul,
          AlternatingMap.smul_apply, map_smul, algebraMap_smul]
        rfl }
    (fun a b => by
      change vol (jacobianWedge hc d f (a * b)) =
        a • vol (jacobianWedge hc d f b) + b • vol (jacobianWedge hc d f a)
      rw [jacobianWedge, d.leibniz, map_add, AlternatingMap.add_apply, map_smul, map_smul,
        AlternatingMap.smul_apply, AlternatingMap.smul_apply, map_add, map_smul, map_smul]
      rfl)

theorem jacobianDerivation_apply (r : R) :
    jacobianDerivation hc d f vol r = vol (jacobianWedge hc d f r) := rfl

/-- The Jacobian derivation kills every equation. -/
theorem jacobianDerivation_equation (i : Fin c) : jacobianDerivation hc d f vol (f i) = 0 := by
  rw [jacobianDerivation_apply, jacobianWedge, AlternatingMap.curryLeft_apply_apply]
  rw [AlternatingMap.map_eq_zero_of_eq (wedgeAlt hc) (Matrix.vecCons (d (f i)) fun i => d (f i))
    (i := 0) (j := i.succ) (by simp) (Fin.succ_ne_zero i).symm, map_zero]

/-- The Jacobian derivation preserves the ideal of the equations. -/
theorem jacobianDerivation_mem_span {r : R} (hr : r ∈ Ideal.span (Set.range f)) :
    jacobianDerivation hc d f vol r ∈ Ideal.span (Set.range f) := by
  induction hr using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [jacobianDerivation_equation]
    exact Ideal.zero_mem _
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ hx hy
  | smul a x hx' hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_right _ _ hx')

/-- A multilinear map changes by an element of `J • ⊤` when every argument does. -/
theorem multilinear_add_sub_mem {P : Type*} [AddCommGroup P] [Module R P] {n : ℕ}
    (Φ : MultilinearMap R (fun _ : Fin n => M) P) (J : Ideal R) (v w : Fin n → M)
    (hw : ∀ i, w i ∈ J • (⊤ : Submodule R M)) :
    Φ (w + v) - Φ v ∈ J • (⊤ : Submodule R P) := by
  classical
  rw [Φ.map_add_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
    Finset.piecewise_empty, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun s hs => ?_
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs)
  have hx : s.piecewise w v = Function.update (s.piecewise w v) i (w i) := by
    rw [← Finset.piecewise_eq_of_mem s w v hi, Function.update_eq_self]
  rw [hx]
  have hmap : (J • (⊤ : Submodule R M)).map (Φ.toLinearMap (s.piecewise w v) i) ≤
      J • (⊤ : Submodule R P) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hmap ⟨w i, hw i, rfl⟩

/-- A linear functional maps `J • ⊤` into `J`. -/
theorem linearMap_smul_top_mem {P : Type*} [AddCommGroup P] [Module R P]
    (g : P →ₗ[R] R) (J : Ideal R) {x : P} (hx : x ∈ J • (⊤ : Submodule R P)) : g x ∈ J := by
  refine Submodule.smul_induction_on hx (fun a ha p _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul, smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha
  · rw [map_add]; exact Ideal.add_mem _ hx hy

/-- **Change of equations.** If `f = A f'` then the two Jacobian derivations differ by
`det A`, modulo the ideal of `f'`. -/
theorem jacobianDerivation_matrix (f' : Fin c → R) (A : Matrix (Fin c) (Fin c) R)
    (hf : ∀ i, f i = ∑ l, A i l * f' l) (r : R) :
    jacobianDerivation hc d f vol r - A.det * jacobianDerivation hc d f' vol r ∈
      Ideal.span (Set.range f') := by
  let J : Ideal R := Ideal.span (Set.range f')
  let Φ := (wedgeAlt (R := R) (M := M) hc).curryLeft (d r)
  let v : Fin c → M := fun i => ∑ l, A i l • d (f' l)
  let w : Fin c → M := fun i => ∑ l, f' l • d (A i l)
  have hdf : (fun i => d (f i)) = w + v := by
    funext i
    rw [hf i, Pi.add_apply, map_sum]
    simp only [Derivation.leibniz, Finset.sum_add_distrib, w, v]
    rw [add_comm]
  have hw : ∀ i, w i ∈ J • (⊤ : Submodule R M) := fun i =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem_smul (Ideal.subset_span ⟨l, rfl⟩) Submodule.mem_top
  have hv : Φ v = A.det • Φ (fun l => d (f' l)) :=
    ArithCoh.Archimedean.alternatingMap_matrix_action Φ A (fun l => d (f' l))
  have hmem := multilinear_add_sub_mem Φ.toMultilinearMap J v w hw
  have := linearMap_smul_top_mem vol J hmem
  rw [map_sub] at this
  rw [jacobianDerivation_apply, jacobianDerivation_apply, jacobianWedge, jacobianWedge, hdf]
  change vol (Φ (w + v)) - A.det * vol (Φ fun l => d (f' l)) ∈ J
  rw [← smul_eq_mul, ← map_smul, ← hv]
  exact this

end ArithCoh.Jorgenson.OmegaAdjKaehler
