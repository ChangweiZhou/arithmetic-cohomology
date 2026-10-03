module

public import RequestProject.SerreLambda.RegularSequenceHom

/-!
# Top coboundaries of the actual finite Hom complex

The top coboundary coordinates generate exactly the actual equation ideal.
The top Hom quotient is consequently the actual quotient B/I. These statements
concern the Hom complex; its comparison with categorical Ext is separate.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda

open ArithCoh.RelativeCanonical

variable {B : Type*} [CommRing B]

@[simp] theorem equationTopCoboundary_one (f : Fin 1 → B)
    (φ : B →ₗ[B] B) :
    equationTopCoboundary f φ = f 0 * φ 1 := by
  change φ (0 + f 0 • (1 : B)) = _
  rw [zero_add]
  exact φ.map_smul (f 0) (1 : B)

/-- The actual dual cone differential has the required negative sign in the
old top coboundary. -/
theorem equationTopCoboundary_succ {n : ℕ} (f : Fin (n + 2) → B)
    (a : EquationHomTerm B (n + 1) (n + 1))
    (b : EquationHomTerm B (n + 1) n) :
    equationTopCoboundary f (a.coprod b) =
      f (Fin.last (n + 1)) * equationTopHomEquiv B (n + 1) a -
        equationTopCoboundary (fun j => f j.castSucc) b := by
  change a (equationDifferential (fun j => f j.castSucc) (n + 1) 0 +
      f (Fin.last (n + 1)) • equationTopGenerator B (n + 1)) +
      b (-equationDifferential (fun j => f j.castSucc) n (equationTopGenerator B (n + 1))) =
    f (Fin.last (n + 1)) * a (equationTopGenerator B (n + 1)) -
      b (equationDifferential (fun j => f j.castSucc) n (equationTopGenerator B (n + 1)))
  rw [map_zero, zero_add, map_smul, map_neg, sub_eq_add_neg]
  rfl

/-- Every coefficient of a top coboundary is in the equation ideal, and every
element of the equation ideal is an actual top coboundary coefficient. -/
theorem equationTopCoboundary_mem_iff : ∀ {n} (f : Fin (n + 1) → B) (r : B),
    (∃ φ, equationTopCoboundary f φ = r) ↔ r ∈ Ideal.span (Set.range f) := by
  intro n
  induction n with
  | zero =>
    intro f r
    have hrange : Set.range f = {f 0} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact congrArg f (by omega : i = 0)
      · intro hx
        exact ⟨0, (Set.mem_singleton_iff.mp hx).symm⟩
    rw [hrange]
    constructor
    · rintro ⟨φ, rfl⟩
      rw [equationTopCoboundary_one]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    · intro hr
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hr
      refine ⟨s • (LinearMap.id : B →ₗ[B] B), ?_⟩
      rw [equationTopCoboundary_one]
      simpa [mul_comm, smul_eq_mul] using hs
  | succ n ih =>
    intro f r
    let g : Fin (n + 1) → B := fun j => f j.castSucc
    rw [span_range_succ]
    constructor
    · rintro ⟨φ, rfl⟩
      obtain ⟨⟨a, b⟩, rfl⟩ :=
        (Module.dualProdDualEquivDual B (EquationTerm B (n + 1) (n + 1))
          (EquationTerm B (n + 1) n)).surjective φ
      rw [Module.dualProdDualEquivDual_apply, equationTopCoboundary_succ]
      apply Submodule.sub_mem
      · apply (show Ideal.span {f (Fin.last (n + 1))} ≤
          Ideal.span (Set.range g) ⊔ Ideal.span {f (Fin.last (n + 1))} from le_sup_right)
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
      · exact (show Ideal.span (Set.range g) ≤
          Ideal.span (Set.range g) ⊔ Ideal.span {f (Fin.last (n + 1))} from le_sup_left)
          ((ih g _).mp ⟨b, rfl⟩)
    · intro hr
      obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hr
      obtain ⟨b, hb⟩ := (ih g x).mpr hx
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hy
      refine ⟨((equationTopHomEquiv B (n + 1)).symm s).coprod (-b), ?_⟩
      rw [equationTopCoboundary_succ, LinearEquiv.apply_symm_apply, map_neg, hb]
      have hs' : f (Fin.last (n + 1)) * s = y := by
        simpa [smul_eq_mul, mul_comm] using hs
      rw [hs']
      simpa [sub_neg_eq_add, add_comm] using hxy

theorem equationTopCoboundary_range {n : ℕ} (f : Fin (n + 1) → B) :
    LinearMap.range (equationTopCoboundary f) = Ideal.span (Set.range f) := by
  ext r
  exact equationTopCoboundary_mem_iff f r

/-- Since every top cochain is a cocycle, its actual top Hom cohomology is
the quotient by the range of the actual penultimate Hom differential. -/
abbrev EquationTopHomQuotient {n : ℕ} (f : Fin (n + 1) → B) :=
  EquationHomTerm B (n + 1) (n + 1) ⧸ LinearMap.range (equationHomDifferential f n)

/-- The actual top Hom quotient, with its scalar coordinate fixed by the
recursive top generator, is the actual equation quotient. -/
def equationTopHomQuotientEquiv {n : ℕ} (f : Fin (n + 1) → B) :
    EquationTopHomQuotient f ≃ₗ[B] B ⧸ Ideal.span (Set.range f) :=
  Submodule.Quotient.equiv (LinearMap.range (equationHomDifferential f n))
    (Ideal.span (Set.range f)) (equationTopHomEquiv B (n + 1)) (by
      rw [← LinearMap.range_comp]
      exact equationTopCoboundary_range f)

/-- The quotient comparison is induced by actual evaluation on the top
vector, rather than chosen from equality of ranks. -/
@[simp] theorem equationTopHomQuotientEquiv_mk {n : ℕ} (f : Fin (n + 1) → B)
    (φ : EquationHomTerm B (n + 1) (n + 1)) :
    equationTopHomQuotientEquiv f (Submodule.Quotient.mk φ) =
      Ideal.Quotient.mk (Ideal.span (Set.range f))
        (φ (equationTopGenerator B (n + 1))) := rfl

end ArithCoh.SerreLambda
