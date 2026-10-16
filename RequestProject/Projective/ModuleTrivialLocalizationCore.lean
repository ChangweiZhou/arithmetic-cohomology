module

public import RequestProject.Projective.QcohAffineH1
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Exact original affine localization helpers and rank-one localization proof.
Source-only candidate; no compile or acceptance is claimed. -/
@[expose] public section
noncomputable section
universe u

namespace ArithCoh.SheafCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom
variable {X : Scheme.{u}}

/-- Extension from `V ∩ D(h)` to `V` after multiplying by a power of `h` (for `V` affine). -/
lemma exists_extend_pow_mul {U V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U) (h : Γ(X, U))
    (x : Γ(X, V ⊓ X.basicOpen h)) :
    ∃ (n : ℕ) (y : Γ(X, V)),
      resO inf_le_left y = resO (inf_le_right.trans (X.basicOpen_le h)) h ^ n * x := by
  have hb : X.basicOpen (resO hVU h) = V ⊓ X.basicOpen h := X.basicOpen_res h (homOfLE hVU).op
  obtain ⟨n, y, hy⟩ := exists_eq_pow_mul_of_isAffineOpen X V hV (resO hVU h)
    (resO (le_of_eq hb) x)
  refine ⟨n, y, ?_⟩
  have := congrArg (resO (le_of_eq hb.symm)) hy
  change resO _ (resO _ y) = resO _ (resO _ (resO hVU h) ^ n * resO _ x) at this
  simp only [map_mul, map_pow, resO_resO, resO_refl] at this
  exact this

/-- `f`-torsion: a section on affine `V` vanishing on `V ∩ D(h)` is killed by a power of `h`. -/
lemma exists_pow_mul_eq_zero_of_res {U V : X.Opens} (hV : IsAffineOpen V) (hVU : V ≤ U)
    (h : Γ(X, U)) (x : Γ(X, V)) (hx : resO (inf_le_left : V ⊓ X.basicOpen h ≤ V) x = 0) :
    ∃ n : ℕ, resO hVU h ^ n * x = 0 := by
  have hb : X.basicOpen (resO hVU h) = V ⊓ X.basicOpen h := X.basicOpen_res h (homOfLE hVU).op
  apply exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hV
  have := congrArg (resO (le_of_eq hb)) hx
  simp only [resO_resO, map_zero] at this
  exact this

end ArithCoh.SheafCoh

namespace ArithCoh.Projective
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves
variable {X : Scheme.{u}} {L : X.Modules}

/-- **Regression: trivialised modules localize.**  A module free of rank one on an affine open `U`
has the localization property on `U` (so `H1_subsingleton_of_localizesOn` recovers the Round-3B
affine vanishing for trivialised sheaves). -/
theorem ModuleTrivialOn.localizesOn {U : X.Opens} (hU : IsAffineOpen U) (t : ModuleTrivialOn L U) :
    LocalizesOn L U := by
  intro V hVU ⟨g, hg⟩ h
  have hV : IsAffineOpen V := hg ▸ hU.basicOpen g
  have hVh : V ⊓ X.basicOpen h ≤ U := inf_le_left.trans hVU
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y0, hy0⟩ := exists_extend_pow_mul hV hVU h (t.e _ hVh x)
    refine ⟨n, (t.e V hVU).symm y0, (t.e _ hVh).injective ?_⟩
    have h1 := t.res V (V ⊓ X.basicOpen h) hVU inf_le_left ((t.e V hVU).symm y0)
    rw [LinearEquiv.apply_symm_apply] at h1
    change t.e _ hVh (resL L inf_le_left _) = _ at h1
    rw [h1, hy0, LinearEquiv.map_smul, smul_eq_mul]
  · obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res hV hVU h (t.e V hVU y) (by
      have h1 := t.res V (V ⊓ X.basicOpen h) hVU inf_le_left y
      change t.e _ hVh (resL L inf_le_left y) = _ at h1
      rw [← h1, hy, map_zero])
    refine ⟨n, (t.e V hVU).injective ?_⟩
    rw [LinearEquiv.map_smul, smul_eq_mul, hn, map_zero]

end ArithCoh.Projective
