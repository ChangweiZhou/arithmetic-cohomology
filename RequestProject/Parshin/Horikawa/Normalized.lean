module
public import RequestProject.Parshin.Horikawa.Local
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Horikawa
open ArithCoh.Parshin.AllPrime

def finiteMass {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f u : ℕ → W → ℝ) (d : ℝ) : ℝ :=
  ∑ p ∈ P, ((∑ w ∈ places p, u p w*f p w)/d)*Real.log p

theorem mass_congr {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f u v : ℕ → W → ℝ) (d : ℝ)
    (h : ∀ p ∈ P, ∀ w ∈ places p, u p w = v p w) :
    finiteMass P places f u d = finiteMass P places f v d := by
  unfold finiteMass
  apply Finset.sum_congr rfl; intro p hp
  congr 2
  apply Finset.sum_congr rfl; intro w hw; rw [h p hp w hw]

theorem mass_add {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f u v : ℕ → W → ℝ) (d : ℝ) :
    finiteMass P places f (fun p w => u p w+v p w) d =
      finiteMass P places f u d+finiteMass P places f v d := by
  simp [finiteMass,add_mul,Finset.sum_add_distrib,add_div]

theorem mass_smul {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f u : ℕ → W → ℝ) (d c : ℝ) :
    finiteMass P places f (fun p w => c*u p w) d = c*finiteMass P places f u d := by
  simp only [finiteMass,mul_assoc,← Finset.mul_sum,mul_div_assoc]

theorem normalized_exact {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (e f j i δ order : ℕ → W → ℝ) {d : ℝ} {D : ℤ}
    (hd : 0 < d) (hprime : ∀ p ∈ P, p.Prime)
    (hcontains : D.natAbs.primeFactors ⊆ P)
    (hdegree : ∀ p ∈ P, ∑ w ∈ places p, e p w*f p w = d)
    (hKlein : ∀ p ∈ P, ∀ w ∈ places p,
      order p w = 2*e p w*(padicValInt p D:ℝ)-18*j p w)
    (hHorikawa : ∀ p ∈ P, ∀ w ∈ places p, order p w = 2*i p w+2*δ p w) :
    Real.log |(D:ℝ)| = finiteMass P places f δ d+9*finiteMass P places f j d+
      finiteMass P places f i d := by
  have hlocal (p : ℕ) (hp : p ∈ P) (w : W) (hw : w ∈ places p) : e p w*(padicValInt p D:ℝ) = δ p w+9*j p w+i p w := by
    have h1 := hKlein p hp w hw; have h2 := hHorikawa p hp w hw; linarith
  have hm : finiteMass P places f (fun p w => δ p w+9*j p w+i p w) d =
      ∑ p ∈ P, (padicValInt p D:ℝ)*Real.log p := by
    unfold finiteMass
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    have hs : (∑ w ∈ places p, (δ p w+9*j p w+i p w)*f p w) = d*(padicValInt p D:ℝ) := by
      calc
        _ = ∑ w ∈ places p, (e p w*f p w)*(padicValInt p D:ℝ) := by
          apply Finset.sum_congr rfl; intro w hw; rw [← hlocal p hp w hw]; ring
        _ = d*(padicValInt p D:ℝ) := by rw [← Finset.sum_mul,hdegree p hp]
    rw [hs]; field_simp
  rw [mass_add,mass_add,mass_smul] at hm
  rw [log_valuation_sum P hprime hcontains]
  exact hm.symm

theorem normalized_split {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f i hyp δ1 : ℕ → W → ℝ) (d : ℝ)
    (hsplit : ∀ p ∈ P, ∀ w ∈ places p, i p w = hyp p w+2*δ1 p w) :
    finiteMass P places f i d = finiteMass P places f hyp d+2*finiteMass P places f δ1 d := by
  have he : finiteMass P places f i d = finiteMass P places f (fun p w => hyp p w+2*δ1 p w) d := by
    unfold finiteMass
    apply Finset.sum_congr rfl; intro p hp
    congr 2
    apply Finset.sum_congr rfl; intro w hw; rw [hsplit p hp w hw]
  rw [he,mass_add,mass_smul]

theorem positive_defect {logD Δ J I cost : ℝ}
    (h : logD = Δ+9*J+I) (hJ : 0 ≤ J) (hI : 0 ≤ I)
    (hcost : |Δ-logD| ≤ cost) :
    0 ≤ logD-Δ ∧ logD-Δ = 9*J+I ∧ 9*J+I ≤ cost := by
  have hc := (abs_le.mp hcost).1
  constructor
  · linarith
  · constructor <;> linarith

theorem finite_mass_nonnegative {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f u : ℕ → W → ℝ) {d : ℝ} (hd : 0 < d)
    (hp : ∀ p ∈ P, p.Prime) (hf : ∀ p ∈ P, ∀ w ∈ places p, 0 ≤ f p w)
    (hu : ∀ p ∈ P, ∀ w ∈ places p, 0 ≤ u p w) : 0 ≤ finiteMass P places f u d := by
  unfold finiteMass
  apply Finset.sum_nonneg
  intro p hmem
  apply mul_nonneg
  · apply div_nonneg _ hd.le
    exact Finset.sum_nonneg (fun w hw => mul_nonneg (hu p hmem w hw) (hf p hmem w hw))
  · apply Real.log_nonneg
    exact_mod_cast (hp p hmem).one_le
end ArithCoh.Parshin.Horikawa
