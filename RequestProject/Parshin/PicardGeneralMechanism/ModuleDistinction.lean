import RequestProject.Parshin.IterationForty.IntegralDiscriminant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardGeneralMechanism

/-- Three residue copies are annihilated by n, unlike the cyclic cube residue.
This rules out even an additive equivalence, hence any linear equivalence. -/
theorem cyclic_cube_not_three_residues (n : ℕ) (hn : 2 ≤ n) :
    ¬Nonempty (ZMod (n^3) ≃+ (Fin 3 → ZMod n)) := by
  rintro ⟨e⟩
  have hkill (x : Fin 3 → ZMod n) : n • x=0 := by
    funext j
    change n • x j=0
    rw [nsmul_eq_mul]
    have hz : (n:ZMod n)=0 := (ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl
    rw [hz,zero_mul]
  have he : e (n • (1:ZMod (n^3)))=e 0 := by
    rw [map_nsmul,hkill,map_zero]
  have hz : (n:ZMod (n^3))=0 := by
    simpa [nsmul_eq_mul] using e.injective he
  have hd := (ZMod.natCast_eq_zero_iff n (n^3)).mp hz
  have hle := Nat.le_of_dvd (by omega : 0 < n) hd
  have hs : 2*n ≤ n*n := Nat.mul_le_mul_right n hn
  have ht : 2*(n*n) ≤ n*(n*n) := Nat.mul_le_mul_right (n*n) hn
  simp only [pow_succ,pow_zero,one_mul] at hle
  nlinarith

/-- Explicit presentation determinants agree; this is not a general theorem
of Fitting presentation independence or an identification of the modules. -/
theorem equal_presentation_determinants {R : Type*} [CommRing R] (s : R) :
    (Matrix.diagonal (![s^3,1,1] : Fin 3 → R)).det=
      (Matrix.diagonal (fun _ : Fin 3 => s)).det := by
  simp [Matrix.det_diagonal,Fin.prod_univ_succ,pow_succ]
end ArithCoh.Parshin.PicardGeneralMechanism
