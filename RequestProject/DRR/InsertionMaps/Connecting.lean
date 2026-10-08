module

public import RequestProject.DRR.InsertionMaps.TwoTerm
public import Mathlib.Algebra.Module.SnakeLemma

/-!
# The extension block is the actual connecting homomorphism

The upper-right block of the integral split differential computes the snake
connecting map into the full cokernel. This ties the determinant construction
to the actual cohomology extension, with integral torsion retained. The result
also proves independence from both sections on cohomology.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR.InsertionMaps.ExactTwoTerm

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  (E : ExactTwoTerm dA dB dC)

def connecting : TwoTermH0 dC →ₗ[R] TwoTermH1 dA :=
  SnakeLemma.δ' dA dB dC E.row0.i E.row0.q E.row0.exact E.row1.i E.row1.q E.row1.exact
    E.square_i E.square_q (LinearMap.ker dC).subtype (LinearMap.exact_subtype_ker_map dC)
    (LinearMap.range dA).mkQ (LinearMap.exact_map_mkQ_range dA)
    E.row0.surjective E.row1.injective

theorem extensionMap_on_cycle (s0 : E.row0.Section) (s1 : E.row1.Section)
    (c : TwoTermH0 dC) : E.row1.i (E.extensionMap s0 s1 c) = dB (s0.1 c) := by
  have hs : ((E.row1.split s1).symm (dB (s0.1 c))).2 = 0 := by
    rw [E.row1.split_symm_snd]
    have hq := LinearMap.congr_fun E.square_q (s0.1 c)
    have h0 : E.row0.q (s0.1 c) = c := LinearMap.congr_fun s0.2 c
    change E.row1.q (dB (s0.1 c)) = dC (E.row0.q (s0.1 c)) at hq
    rw [hq, h0]
    exact c.2
  have hp : (E.extensionMap s0 s1 c, 0) = (E.row1.split s1).symm (dB (s0.1 c)) := by
    apply Prod.ext
    · rfl
    · exact hs.symm
  have he := congrArg (E.row1.split s1) hp
  simpa only [ExactRow.split_apply, map_zero, add_zero, LinearEquiv.apply_symm_apply] using he

/-- Equality with the canonical snake connecting map, on every cycle. -/
theorem connecting_eq_extension (s0 : E.row0.Section) (s1 : E.row1.Section)
    (c : TwoTermH0 dC) :
    E.connecting c = (Submodule.Quotient.mk (E.extensionMap s0 s1 c) : TwoTermH1 dA) := by
  exact SnakeLemma.δ'_eq dA dB dC E.row0.i E.row0.q E.row0.exact E.row1.i E.row1.q
    E.row1.exact E.square_i E.square_q (LinearMap.ker dC).subtype
    (LinearMap.exact_subtype_ker_map dC) (LinearMap.range dA).mkQ
    (LinearMap.exact_map_mkQ_range dA) E.row0.surjective E.row1.injective c
    (s0.1 c) (LinearMap.congr_fun s0.2 c) (E.extensionMap s0 s1 c)
    (E.extensionMap_on_cycle s0 s1 c)

theorem extensionMap_class_section_independent
    (s0 t0 : E.row0.Section) (s1 t1 : E.row1.Section) (c : TwoTermH0 dC) :
    (Submodule.Quotient.mk (E.extensionMap t0 t1 c) : TwoTermH1 dA) =
      Submodule.Quotient.mk (E.extensionMap s0 s1 c) := by
  rw [← E.connecting_eq_extension t0 t1 c, ← E.connecting_eq_extension s0 s1 c]

end ArithCoh.DRR.InsertionMaps.ExactTwoTerm
