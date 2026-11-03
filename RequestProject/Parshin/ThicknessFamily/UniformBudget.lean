import Mathlib.Tactic

/-! Conditional consumers: height comparison and arithmetic Noether are premises.
The degree relations below are numerical consequences, not geometric producers. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.ThicknessFamily

theorem degree_relations (lambda kappa : ℚ)
    (hPetri : 9*lambda=1+26) (hMumford : 12*lambda=kappa+26) :
    lambda=3 ∧ kappa=10 ∧ kappa-3*26 = -68 := by
  constructor
  · linarith
  constructor <;> linarith

/-- Explicit uniform error from the three comparison errors and Noether. -/
theorem noether_error {h W D delta c L CH CD CE : ℝ}
    (hn : 12*h=W+D+delta+c)
    (hh : |h-(3/2)*L|≤CH) (hd : |D-13*L|≤CD) (he : |delta|≤CE) :
    |W-5*L|≤12*CH+CD+CE+|c| := by
  obtain ⟨hhl, hhu⟩ := abs_le.mp hh
  obtain ⟨hdl, hdu⟩ := abs_le.mp hd
  obtain ⟨hel, heu⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith [neg_abs_le c, le_abs_self c]

theorem signed_margin_error {W D delta L CW CD CE : ℝ}
    (hw : |W-5*L|≤CW) (hd : |D-13*L|≤CD) (he : |delta|≤CE) :
    |W-3*(D+delta)+34*L|≤CW+3*CD+3*CE := by
  obtain ⟨hwl, hwu⟩ := abs_le.mp hw
  obtain ⟨hdl, hdu⟩ := abs_le.mp hd
  obtain ⟨hel, heu⟩ := abs_le.mp he
  apply abs_le.mpr
  constructor <;> linarith

theorem slope_error {W D L CW CD : ℝ}
    (hw : |W-5*L|≤CW) (hd : |D-13*L|≤CD) :
    |W-(5/13)*D|≤CW+(5/13)*CD := by
  obtain ⟨hwl, hwu⟩ := abs_le.mp hw
  obtain ⟨hdl, hdu⟩ := abs_le.mp hd
  apply abs_le.mpr
  constructor <;> linarith

theorem uniform_noether {I : Type*} (h W D delta L : I → ℝ) (c CH CD CE : ℝ)
    (hn : ∀ a, 12*h a=W a+D a+delta a+c)
    (hh : ∀ a, |h a-(3/2)*L a|≤CH)
    (hd : ∀ a, |D a-13*L a|≤CD) (he : ∀ a, |delta a|≤CE) :
    ∃ C, ∀ a, |W a-5*L a|≤C ∧
      |W a-3*(D a+delta a)+34*L a|≤C+3*CD+3*CE ∧
      W a≤(5/13)*D a+C+(5/13)*CD := by
  refine ⟨12*CH+CD+CE+|c|, ?_⟩
  intro a
  have hw := noether_error (hn a) (hh a) (hd a) (he a)
  refine ⟨hw, signed_margin_error hw (hd a) (he a), ?_⟩
  have hs := (abs_le.mp (slope_error hw (hd a))).2
  linarith
end ArithCoh.Parshin.ThicknessFamily
