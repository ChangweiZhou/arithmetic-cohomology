module

public import RequestProject.PNSerreDuality.ActualMatrix
public import RequestProject.PNSerreDuality.H0CupSections

/-! The normalized cup/trace pairing commutes with actual multiplication maps
between different twists. This does not yet construct a duality map for a total
complex; it records the actual transpose square needed by that construction. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Geom ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)

/-- Associativity and commutativity of genuine section multiplication give the
actual sheaf-map square, even when the two twisting degrees differ. -/
theorem globalSectionMul_transpose_square {a b d : ℤ} (hd : d + a = b)
    (s : Γ(PNTwist R N d, ⊤)) (x : Γ(PNTwist R N a, ⊤)) :
    globalSectionMul R N (show d + (-b-N-1) = -a-N-1 by omega) s ≫
        globalSectionMul R N (show a + (-a-N-1) = -((N : ℤ)+1) by ring) x =
      globalSectionMul R N (show b + (-b-N-1) = -((N : ℤ)+1) by ring)
        (PNTwist_mul R N hd ⊤ s x) := by
  ext W y
  change PNTwist_mul R N (show a + (-a-N-1) = -((N : ℤ)+1) by ring) W
      ((PNTwist R N a).presheaf.map (homOfLE le_top).op x)
      (PNTwist_mul R N (show d + (-b-N-1) = -a-N-1 by omega) W
        ((PNTwist R N d).presheaf.map (homOfLE le_top).op s) y) =
    PNTwist_mul R N (show b + (-b-N-1) = -((N : ℤ)+1) by ring) W
      ((PNTwist R N b).presheaf.map (homOfLE le_top).op
        (PNTwist_mul R N hd ⊤ s x)) y
  rw [PNTwist_mul_res]
  apply ChartSec.ext'
  intro i
  change _ * (_ * _) = (_ * _) * _
  ring

/-- The trace pairing's varying-twist transpose identity, on actual derived
cohomology. Both maps come from multiplication by the same genuine section. -/
theorem serrePairingPN_mul_natural (hN : 0 < N) {a b d : ℤ} (hd : d + a = b)
    (s : HR (pnBase R N) (PNTwist R N d) 0)
    (x : HR (pnBase R N) (PNTwist R N a) 0)
    (y : HR (pnBase R N) (PNTwist R N (-b-N-1)) N) :
    serrePairingPN R hN b (twistCup0 R N hd 0 s x) y =
      serrePairingPN R hN a x
        (twistCup0 R N (show d + (-b-N-1) = -a-N-1 by omega) N s y) := by
  rw [serrePairingPN_apply, serrePairingPN_apply]
  congr 1
  change globalSectionMulCohomology R N
      (show b + (-b-N-1) = -((N : ℤ)+1) by ring)
      (H0AddEquiv (modAb (PNTwist R N b)) ⊤ (twistCup0 R N hd 0 s x)) N y = _
  rw [h0_twistCup0_sections]
  unfold twistCup0
  change H'map ((SheafOfModules.toSheaf _).map
      (globalSectionMul R N (show b + (-b-N-1) = -((N : ℤ)+1) by ring) (PNTwist_mul R N hd ⊤
        (H0AddEquiv (modAb (PNTwist R N d)) ⊤ s)
        (H0AddEquiv (modAb (PNTwist R N a)) ⊤ x)))) N ⊤ y =
    H'map ((SheafOfModules.toSheaf _).map (globalSectionMul R N (show a + (-a-N-1) = -((N : ℤ)+1) by ring)
      (H0AddEquiv (modAb (PNTwist R N a)) ⊤ x))) N ⊤
      (H'map ((SheafOfModules.toSheaf _).map (globalSectionMul R N (show d + (-b-N-1) = -a-N-1 by omega)
        (H0AddEquiv (modAb (PNTwist R N d)) ⊤ s))) N ⊤ y)
  rw [← H'map_comp, ← Functor.map_comp, globalSectionMul_transpose_square]

/-- The genuine degree-one monomial X₀ on P¹, in the accepted monomial basis. -/
def p1X0Class : HR (pnBase R 1) (PNTwist R 1 1) 0 :=
  pnMonomialBasis R (show 0 < 1 by decide) 1
    ⟨fun i : Fin 2 => if i = 0 then 1 else 0, by decide⟩

/-- The normalized transpose square for X₀ : O(-3) → O(-2). This tests the
varying-twist map; it is not yet the total-complex duality regression. -/
theorem p1X0_trace_transpose
    (x : HR (pnBase R 1) (PNTwist R 1 0) 0)
    (y : HR (pnBase R 1) (PNTwist R 1 (-(1 : ℤ)-(1 : ℕ)-1)) 1) :
    serrePairingPN R (show 0 < 1 by decide) 1
      (twistCup0 R 1 (show (1 : ℤ) + 0 = 1 by decide) 0 (p1X0Class R) x) y =
    serrePairingPN R (show 0 < 1 by decide) 0 x
      (twistCup0 R 1 (show (1 : ℤ) + (-(1 : ℤ)-(1 : ℕ)-1) = -(0 : ℤ)-(1 : ℕ)-1 by decide) 1 (p1X0Class R) y) := by
  exact serrePairingPN_mul_natural R 1 (show 0 < 1 by decide)
    (show (1 : ℤ) + 0 = 1 by decide) (p1X0Class R) x y

end ArithCoh.PNSerre
