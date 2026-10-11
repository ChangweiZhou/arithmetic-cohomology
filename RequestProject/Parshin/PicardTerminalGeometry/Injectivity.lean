import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardTerminalGeometry

/-- One-step nonzerodivisor control implies all powers are nonzerodivisors. -/
theorem power_torsion_free {B : Type*} [CommRing B] (s : B)
    (hs : ∀ b, s*b=0 → b=0) (n : ℕ) (b : B) : s^n*b=0 → b=0 := by
  induction n with
  | zero => simpa
  | succ n hn =>
    intro h
    apply hn
    apply hs
    simpa [pow_succ',mul_assoc] using h

/-- Generic injectivity plus source torsion-freeness gives genuine injectivity.
The source may be reducible; no domain hypothesis hides the torsion argument. -/
theorem injective_of_generic_injective {B A Bs As : Type*}
    [CommRing B] [CommRing A] [CommRing Bs] [CommRing As]
    [Algebra B Bs] [Algebra A As] (f : B →+* A) (s : B)
    [IsLocalization.Away s Bs] [IsLocalization.Away (f s) As]
    (hs : ∀ b, s*b=0 → b=0)
    (hgen : Function.Injective (IsLocalization.Away.map Bs As f s)) :
    Function.Injective f := by
  have hkill := (IsLocalization.Away.map_injective_iff (S := Bs) As f s).mp hgen
  apply (injective_iff_map_eq_zero f).mpr
  intro b hb
  obtain ⟨n,hn⟩ := hkill b hb
  exact power_torsion_free s hs n b hn

/-- A free basis supplies the torsion argument for a monic cover algebra.
In particular the AdjoinRoot power basis of a monic cubic can be used here. -/
theorem basis_torsion_free {B A ι : Type*} [CommRing B] [CommRing A] [Algebra B A]
    (basis : Module.Basis ι B A) (s : B) (hs : ∀ b, s*b=0 → b=0) :
    ∀ a : A, (algebraMap B A s)*a=0 → a=0 := by
  intro a ha
  apply basis.repr.injective
  ext i
  have h : s*(basis.repr a i)=0 := by
    have hh := congrArg (fun x : A => basis.repr x i) ha
    simpa [←Algebra.smul_def] using hh
  simpa using hs (basis.repr a i) h

end ArithCoh.Parshin.PicardTerminalGeometry
