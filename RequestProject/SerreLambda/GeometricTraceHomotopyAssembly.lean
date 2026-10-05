module

public import RequestProject.SerreLambda.FiniteModelShiftedDualNaturality

/-! Small literal chain-homotopy composition, proved before substituting
large geometric maps. Every input is an actual lift homotopy or the already
proved shifted-dual coordinate square. -/

@[expose] public section
noncomputable section
open CategoryTheory HomologicalComplex ArithCoh.PNSerre
namespace ArithCoh.SerreLambda
variable {R : Type} [CommRing R]

/-- Combine the two genuine lift homotopies and the literal dual coordinate
square. The source and target trace factors remain opaque. -/
def geometricTraceHomotopyAssembly
    {A A' B B' S T D D' : CochainComplex (ModuleCat R) ℤ} (s : ℤ)
    (a : A ⟶ S) (a' : A' ⟶ S) (f : A ⟶ A')
    (v : B ⟶ T) (v' : B' ⟶ T) (g : B ⟶ B')
    (t : T ⟶ dualCx S s) (e : dualCx A s ⟶ D) (e' : dualCx A' s ⟶ D') (d : D' ⟶ D)
    (Ha : Homotopy a (f ≫ a')) (Hv : Homotopy v (g ≫ v'))
    (hc : dualCxMap f ≫ e = e' ≫ d) :
    Homotopy (v ≫ t ≫ dualCxMap a ≫ e)
      (g ≫ v' ≫ t ≫ dualCxMap a' ≫ e' ≫ d) := by
  have H1 := ((dualCxHomotopy (N := s) Ha).compLeft (v ≫ t)).compRight e
  have H2 := Hv.compRight (t ≫ dualCxMap a' ≫ e' ≫ d)
  simp only [dualCxMap_comp, Category.assoc, hc] at H1
  simpa only [Category.assoc] using H1.trans H2

section TwoTerm
variable {P0 P1 Q0 Q1 S0 S1 T0 T1 : Type}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  [AddCommGroup T0] [Module R T0] [AddCommGroup T1] [Module R T1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  {dS : S0 →ₗ[R] S1} {dT : T0 →ₗ[R] T1}

/-- Reassociate the same original two component maps. -/
theorem twoTermHom_comp_assoc (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (h : TwoTermHom dS dT) : (h.comp g).comp f = h.comp (g.comp f) := by
  apply TwoTermHom.ext' <;> rfl
end TwoTerm
end ArithCoh.SerreLambda
