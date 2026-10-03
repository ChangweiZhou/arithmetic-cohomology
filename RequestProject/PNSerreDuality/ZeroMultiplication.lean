module
public import RequestProject.PNSerreDuality.ZeroPairing
public import RequestProject.PNSerreDuality.H0CupSections
public import RequestProject.PNSerreDuality.LaurentMultiplication
public import RequestProject.PNSerreDuality.LaurentProductLemmas
/-! Actual zero-dimensional multiplication is multiplication of the unique Laurent coefficients. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
open ArithCoh.ProjectiveFiniteness ArithCoh.Laurent
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
theorem p0LaurentPiece_single (n : ℤ) (p : p0LaurentPiece R n) :
    p.val = Finsupp.single (p0Exponent n) (p.val (p0Exponent n)) := by
  classical
  ext a
  by_cases ha : a = p0Exponent n
  · subst a; simp
  · have hp : p.val a = 0 := by
      by_contra h
      have hp' := p.property
      rw [Finsupp.mem_supported] at hp'
      have hs := hp' (Finsupp.mem_support_iff.mpr h)
      exact ha hs
    simp [ha, hp]
theorem p0Coefficient_eq (n : ℤ) (x : HR (pnBase R 0) (PNTwist R 0 n) 0) :
    p0CohomologyCoefficient R n x = (p0TwistH0LaurentEquiv R n x).val (p0Exponent n) := rfl

theorem p0SectionLaurent_mul {a b k : ℤ} (hk : a+b=k)
    (s : Γ(PNTwist R 0 a, ⊤)) (t : Γ(PNTwist R 0 b, ⊤)) :
    p0SectionLaurent R k (PNTwist_mul R 0 hk ⊤ s t) =
      laurentProduct R 0 (p0SectionLaurent R a s) (p0SectionLaurent R b t) := by
  change Λ k (Finset.singleton_nonempty (0 : Fin 1))
    (twistRes k le_top (PNTwist_mul R 0 hk ⊤ s t)) = _
  have hres := PNTwist_mul_res R 0 hk
    (show stdInter R 0 ({0} : Finset (Fin 1)) ≤ ⊤ from le_top) s t
  change twistRes k le_top (PNTwist_mul R 0 hk ⊤ s t) =
    PNTwist_mul R 0 hk _ (twistRes a le_top s) (twistRes b le_top t) at hres
  rw [hres]
  exact laurent_mul R 0 hk (Finset.singleton_nonempty (0 : Fin 1)) _ _

theorem p0Cup_coefficient {a b k : ℤ} (hk : a+b=k)
    (x : HR (pnBase R 0) (PNTwist R 0 a) 0)
    (y : HR (pnBase R 0) (PNTwist R 0 b) 0) :
    p0CohomologyCoefficient R k (twistCup0 R 0 hk 0 x y) =
      p0CohomologyCoefficient R a x * p0CohomologyCoefficient R b y := by
  have h : (p0TwistH0LaurentEquiv R k (twistCup0 R 0 hk 0 x y)).val =
      laurentProduct R 0 (p0TwistH0LaurentEquiv R a x).val
        (p0TwistH0LaurentEquiv R b y).val := by
    change p0SectionLaurent R k (H0AddEquiv (modAb (PNTwist R 0 k)) ⊤ (twistCup0 R 0 hk 0 x y)) = _
    rw [h0_twistCup0_sections]
    exact p0SectionLaurent_mul R hk _ _
  rw [p0LaurentPiece_single R a, p0LaurentPiece_single R b] at h
  have he : p0Exponent a + p0Exponent b = p0Exponent k := by
    funext i
    exact hk
  rw [laurentProduct_single, he] at h
  rw [p0Coefficient_eq, h, Finsupp.single_eq_same, p0Coefficient_eq, p0Coefficient_eq]
/-- At N=0 the perfect coordinate comparison is precisely actual multiplication followed by trace. -/
theorem p0CoordinateDuality_eq_cup (n : ℤ)
    (x : HR (pnBase R 0) (PNTwist R 0 n) 0)
    (y : HR (pnBase R 0) (PNTwist R 0 (-n-1)) 0) :
    p0CoordinateDuality R n y x =
      pnTraceZero R (twistCup0 R 0 (show n+(-n-1)=(-1:ℤ) by ring) 0 x y) := by
  rw [p0CoordinateDuality_apply]
  exact (p0Cup_coefficient R (show n+(-n-1)=(-1:ℤ) by ring) x y).symm
end ArithCoh.PNSerre
