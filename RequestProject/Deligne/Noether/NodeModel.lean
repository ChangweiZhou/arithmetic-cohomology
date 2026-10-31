import RequestProject.Deligne.Noether.NodeGeometry
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Faltings 1984, §6 (N13, node part): the model node `xy = t`

`modelNode_localIntersection`: in `k[x,y]` the ideal `(x,y)` is maximal (`span_X01_eq_ker`) and
`ℓ(k[x,y]/(x,y)) = 1`, so the local premise of `node_localIntersection_eq_one` is met by the
actual node of the family `xy = t`.
-/

set_option autoImplicit false
open MvPolynomial

namespace ArithCoh.Deligne.Noether

/-- In `k[x, y]`, `(x, y)` is the kernel of the constant coefficient. -/
theorem span_X01_eq_ker (k : Type*) [Field k] :
    (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) k)) = RingHom.ker (constantCoeff) := by
  have hs : ({X 0, X 1} : Set (MvPolynomial (Fin 2) k)) = X '' Set.univ := by
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.image_univ, Set.mem_range]
    constructor
    · rintro (h | h) <;> exact ⟨_, h.symm⟩
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  ext p
  rw [hs, mem_ideal_span_X_image, RingHom.mem_ker, constantCoeff_eq]
  constructor
  · intro h
    by_contra hc
    obtain ⟨i, -, hi⟩ := h 0 (Finsupp.mem_support_iff.mpr hc)
    exact hi rfl
  · intro h m hm
    have hm0 : m ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.mp hm) h
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    exact ⟨i, Set.mem_univ _, hi⟩

/-- **The model node `xy = t` over a field.** In `k[x, y]` the branches `x = 0`, `y = 0` meet with
local intersection number `ℓ(k[x,y]/(x,y)) = 1`; the premise of `node_localIntersection_eq_one`
is satisfied by the actual node. -/
theorem modelNode_localIntersection (k : Type*) [Field k] :
    Module.length (MvPolynomial (Fin 2) k)
      (MvPolynomial (Fin 2) k ⧸ (Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) k))) = 1 := by
  apply node_localIntersection_eq_one
  rw [span_X01_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨C a, constantCoeff_C _ a⟩)

end ArithCoh.Deligne.Noether
