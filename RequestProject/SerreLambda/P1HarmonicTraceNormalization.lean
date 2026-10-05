module

public import RequestProject.PNSerreDuality.LaurentDuality
public import RequestProject.PNSerreDuality.TwistCechLaurentComplex
public import RequestProject.DRR.ReversedDual
public import RequestProject.Arith.TwoTermQuasiIso

/-! Coordinate-pinned P¹ finite trace on the original PN Laurent/Čech path.
The two maps below are the literal components of `harmonicTraceMap`, with
their monomial values exposed before determinant transport. They do not
assume a trace comparison or an intended Serre map as an input. -/

@[expose] public section
noncomputable section
open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (n : ℤ)

/-- Original harmonic degree-zero coordinates, retaining each Laurent cochain. -/
def p1HarmonicZeroCoordinates : harmonicTerm R 1 n 0 ≃ₗ[R] H0sub R 1 n :=
  LinearEquiv.ofEq _ _ (harmonicTerm_zero n)

/-- Original harmonic degree-one coordinates, retaining each Laurent cochain. -/
def p1HarmonicOneCoordinates : harmonicTerm R 1 n 1 ≃ₗ[R] HNsub R 1 n :=
  LinearEquiv.ofEq _ _ (harmonicTerm_top (by decide) n)

/-- The actual residue component in degree zero. -/
def p1HarmonicTrace0 : H0sub R 1 (-n - 2) ≃ₗ[R] Module.Dual R (HNsub R 1 n) :=
  LinearEquiv.ofBijective
    (((laurentPairingBilin R 1 1).compl₁₂ (HNsub R 1 n).subtype
      (H0sub R 1 (-n - 2)).subtype).flip)
    (bijective_pairing_zero (a := n) (b := -n - 2) (by omega)
      rfl rfl rfl _ (fun _ _ => rfl))

/-- The actual residue component in degree one. -/
def p1HarmonicTrace1 : HNsub R 1 (-n - 2) ≃ₗ[R] Module.Dual R (H0sub R 1 n) :=
  LinearEquiv.ofBijective
    (((laurentPairingBilin R 1 0).compl₁₂ (H0sub R 1 n).subtype
      (HNsub R 1 (-n - 2)).subtype).flip)
    (bijective_pairing_top (a := n) (b := -n - 2) (by omega)
      rfl rfl rfl _ (fun _ _ => rfl))

/-- This is the original harmonic trace's degree-zero component, not a
separately chosen perfect pairing. -/
theorem p1HarmonicTrace0_original
    (y : harmonicTerm R 1 (-n - 2) 0) (x : harmonicTerm R 1 n (1 - 0)) :
    ((harmonicTraceMap R 1 n (-n - 2)).f 0).hom y x =
      p1HarmonicTrace0 R n (p1HarmonicZeroCoordinates R (-n - 2) y)
        (p1HarmonicOneCoordinates R n x) := rfl

/-- The original harmonic trace's degree-one component retains the same
positive coefficient-extraction convention. -/
theorem p1HarmonicTrace1_original
    (y : harmonicTerm R 1 (-n - 2) 1) (x : harmonicTerm R 1 n (1 - 1)) :
    ((harmonicTraceMap R 1 n (-n - 2)).f 1).hom y x =
      p1HarmonicTrace1 R n (p1HarmonicOneCoordinates R (-n - 2) y)
        (p1HarmonicZeroCoordinates R n x) := rfl

/-- The degree-one component sends each reflected monomial to the actual
dual basis functional, with coefficient exactly one. -/
theorem p1HarmonicTrace1_basis (i j : polyFin 1 n) :
    p1HarmonicTrace1 R n
      (hNBasis R 1 (-n - 2) (reflectEquiv (show (-n - 2) + n = -(1 : ℤ) - 1 by omega) j))
      (h0Basis R 1 n i) = if i = j then 1 else 0 := by
  change laurentPairing 0 (h0Basis R 1 n i : (constSys (Fin 2) R).Cochain)
    (hNBasis R 1 (-n - 2) (reflectEquiv (show (-n - 2) + n = -(1 : ℤ) - 1 by omega) j) :
      (constSys (Fin 2) R).Cochain) = _
  rw [h0Basis_apply, hNBasis_apply, reflectEquiv_apply]
  unfold laurentPairing
  rw [suf_zero', topC_univ, constC, if_pos card_pre_zero, laurentTrace_single]
  simp only [add_eq_topExp_iff, reflect_reflect]
  by_cases hij : i = j
  · subst j
    simp
  · rw [if_neg hij, if_neg]
    intro h
    exact hij (Subtype.ext h)

/-- The complementary component has the same Kronecker normalization,
including all negative twists, before any determinant-class quotient. -/
theorem p1HarmonicTrace0_basis (i j : polyFin 1 (-n - 2)) :
    p1HarmonicTrace0 R n (h0Basis R 1 (-n - 2) j)
      (hNBasis R 1 n (reflectEquiv (show n + (-n - 2) = -(1 : ℤ) - 1 by omega) i)) =
        if i = j then 1 else 0 := by
  change laurentPairing 1
    (hNBasis R 1 n (reflectEquiv (show n + (-n - 2) = -(1 : ℤ) - 1 by omega) i) :
      (constSys (Fin 2) R).Cochain)
    (h0Basis R 1 (-n - 2) j : (constSys (Fin 2) R).Cochain) = _
  rw [hNBasis_apply, h0Basis_apply, reflectEquiv_apply]
  unfold laurentPairing
  rw [pre_top, topC_univ, constC, if_pos card_suf_top, laurentTrace_single]
  simp only [add_eq_topExp_iff]
  by_cases hij : i = j
  · subst j
    simp
  · rw [if_neg hij, if_neg]
    intro h
    exact hij (Subtype.ext (reflect_injective h))

/-- The zero-differential finite trace is fixed by the original Laurent
harmonic inclusions and coefficient extraction in both degrees. -/
def p1HarmonicTrace :
    TwoTermHomotopyEquiv
      (0 : H0sub R 1 (-n - 2) →ₗ[R] HNsub R 1 (-n - 2))
      (DRR.dualD (0 : H0sub R 1 n →ₗ[R] HNsub R 1 n)) where
  hom := {
    f0 := (p1HarmonicTrace0 R n).toLinearMap
    f1 := (p1HarmonicTrace1 R n).toLinearMap
    comm := by simp }
  inv := {
    f0 := (p1HarmonicTrace0 R n).symm.toLinearMap
    f1 := (p1HarmonicTrace1 R n).symm.toLinearMap
    comm := by simp }
  homInvId := {
    h := 0
    h0 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x; simp [TwoTermHom.comp, TwoTermHom.id] }

/-- The geometric model map uses the original harmonic inclusion followed
by the actual Laurent-to-sheaf-Čech isomorphism. -/
def p1HarmonicToActualCech :=
  harmonicIncl R 1 n ≫ (twistLaurentCechIso R 1 n).hom

theorem p1HarmonicToActualCech_quasiIso :
    QuasiIso (p1HarmonicToActualCech R n) := by
  letI : QuasiIso (harmonicIncl R 1 n) :=
    (laurentRetraction R 1 (by decide) n).quasiIso_inv
  exact inferInstanceAs (QuasiIso (_ ≫ _))

/-- For the zero-differential harmonic models, an equality on actual kernel
and full cokernel determines the literal two-component map. Consequently a
proved cohomological trace square loses no finite-map normalization data. -/
theorem twoTermZeroHom_eq_of_cohomology
    {S : Type*} [CommRing S]
    {P0 P1 Q0 Q1 : Type*} [AddCommGroup P0] [Module S P0]
    [AddCommGroup P1] [Module S P1] [AddCommGroup Q0] [Module S Q0]
    [AddCommGroup Q1] [Module S Q1]
    (f g : TwoTermHom (0 : P0 →ₗ[S] P1) (0 : Q0 →ₗ[S] Q1))
    (h0 : f.H0map = g.H0map) (h1 : f.H1map = g.H1map) : f = g := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro x
    exact congrArg (fun h => (h ⟨x, by simp⟩ : Q0)) h0
  · apply LinearMap.ext
    intro x
    have h := congrArg (fun h => h (Submodule.Quotient.mk x)) h1
    simp only [TwoTermHom.H1map_mk] at h
    have h' := congrArg
      (Submodule.quotEquivOfEqBot (LinearMap.range (0 : Q0 →ₗ[S] Q1))
        LinearMap.range_zero) h
    simpa only [Submodule.quotEquivOfEqBot_apply_mk] using h'

end ArithCoh.SerreLambda
