module
public import RequestProject.Parshin.AllPrime.Frames
public import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.K4Pencil ArithCoh.Parshin.AllPrime

theorem mod_eleven_no_root : ∀ t : ZMod 11, D t ≠ 0 := by
  decide +kernel

theorem mod_eleven_homogeneous : ∀ u v : ZMod 11,
    homogeneousD u v = 0 → u = 0 ∧ v = 0 := by
  decide +kernel

theorem primitive_homogeneous_nonzero {u v : ℤ} (hcop : IsCoprime u v) :
    homogeneousD u v ≠ 0 := by
  intro h
  have hh : homogeneousD (u:ZMod 11) (v:ZMod 11) = 0 := by
    simpa [homogeneousD] using congrArg (fun n : ℤ => (n:ZMod 11)) h
  rcases mod_eleven_homogeneous (u:ZMod 11) (v:ZMod 11) hh with ⟨hu,hv⟩
  have hdu := (ZMod.intCast_zmod_eq_zero_iff_dvd u 11).mp hu
  have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd v 11).mp hv
  rcases hcop with ⟨a,b,hab⟩
  have hunit : (11:ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (hdu.mul_left a) (hdv.mul_left b)
  norm_num at hunit

theorem rational_parameter_nonzero {u v : ℤ} (hcop : IsCoprime u v) (hv : v ≠ 0) :
    D ((u:ℝ)/(v:ℝ)) ≠ 0 := by
  intro h
  have hh : (homogeneousD u v : ℤ) = 0 := by
    have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast hv
    have hc : ((homogeneousD u v : ℤ):ℝ) = homogeneousD (u:ℝ) (v:ℝ) := by
      simp [homogeneousD]
    have hz : homogeneousD (u:ℝ) (v:ℝ) = 0 := by
      rw [homogeneous_division _ _ hvR,h,mul_zero]
    rw [← hc] at hz
    exact_mod_cast hz
  exact primitive_homogeneous_nonzero hcop hh

theorem rational_no_projective_singular_point {u v : ℤ}
    (hcop : IsCoprime u v) (hv : v ≠ 0) :
    ¬ ∃ x y z : ℂ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      partialX ((u:ℂ)/(v:ℂ)) x y z = 0 ∧
      partialY ((u:ℂ)/(v:ℂ)) x y z = 0 ∧
      partialZ ((u:ℂ)/(v:ℂ)) x y z = 0 := by
  apply not_exists.mpr
  intro x
  apply not_exists.mpr
  intro y
  apply not_exists.mpr
  intro z
  intro hs
  apply no_projective_singular_point (n := ((u:ℂ)/(v:ℂ))) ?_ x y z hs.1
  · exact ⟨hs.2.1,hs.2.2.1,hs.2.2.2⟩
  · have hreal := rational_parameter_nonzero hcop hv
    have hc : D ((u:ℂ)/(v:ℂ)) = ((D ((u:ℝ)/(v:ℝ)):ℝ):ℂ) := by
      simp [D]
    rw [hc]
    exact Complex.ofReal_ne_zero.mpr hreal
end ArithCoh.Parshin.Atlas
