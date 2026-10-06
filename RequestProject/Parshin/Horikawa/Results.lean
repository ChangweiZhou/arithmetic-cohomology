module
public import RequestProject.Parshin.Horikawa.Compact
public import RequestProject.Parshin.Horikawa.Multiplication
public import RequestProject.Parshin.Horikawa.Valuations
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators ComplexOrder
namespace ArithCoh.Parshin.Horikawa
open ArithCoh.Parshin ArithCoh.Parshin.Ramification ArithCoh.Parshin.K4Pencil ArithCoh.Parshin.ModuliChart

/-- Assemble the intrinsic identity from the local integral modular/divisor
orders and the arithmetic degree of that actual section. No final finite
identity or self-intersection estimate is a field. -/
theorem intrinsic_from_local {W : Type*} (P : Finset ℕ) (places : ℕ → Finset W)
    (f order i δ δ0 δ1 hyp : ℕ → W → ℝ) (d : ℝ) {h e δF modularLog : ℝ}
    (horder : ∀ p ∈ P, ∀ w ∈ places p, order p w = 2*i p w+2*δ p w)
    (hI : ∀ p ∈ P, ∀ w ∈ places p, i p w = hyp p w+2*δ1 p w)
    (hδ : ∀ p ∈ P, ∀ w ∈ places p, δ p w = δ0 p w+δ1 p w)
    (hdegree : 18*h = finiteMass P places f order d-modularLog)
    (hN : noether 3 h e (finiteMass P places f δ d) δF) :
    e = 1/3*finiteMass P places f δ0 d+3*finiteMass P places f δ1 d+
      4/3*finiteMass P places f hyp d+phi δF modularLog := by
  have ho := mass_congr P places f order (fun p w => 2*i p w+2*δ p w) d horder
  rw [mass_add,mass_smul,mass_smul] at ho
  have hi := normalized_split P places f i hyp δ1 d hI
  have hd := mass_congr P places f δ (fun p w => δ0 p w+δ1 p w) d hδ
  rw [mass_add] at hd
  have hdeg : 18*h = 2*finiteMass P places f i d+2*finiteMass P places f δ d-modularLog := by linarith
  exact stable_splitting (intrinsic_identity hdeg hN) hd hi

/-- The full punctured-polydisc conclusion keeps the linear proximity sum.
The signed delta term is bounded only with the stated Wilms input. -/
theorem multiscale_boundary_bound {e Δ I S r δ C W : ℝ} {T w : Fin 6 → ℝ}
    {A E : Matrix (Fin 3) (Fin 3) ℂ}
    (he : e = 1/3*Δ+4/3*I+4/3*S-4/3*r-6*Real.log (collarGram w A+E).det.re-δ+12*Real.log (2*Real.pi))
    (hT : ∀ i, 0 < T i) (hw : ∀ i, T i/2 ≤ w i)
    (hA : 1/2 ≤ Complex.normSq A.det) (hE : E.PosSemidef)
    (hr : -C ≤ r) (hδ : -W ≤ δ) :
    e ≤ 1/3*Δ+4/3*I+4/3*S-6*Real.log (psi T)+
      (4/3*C+W-6*Real.log (2*Real.pi)+12*Real.log 4) := by
  have hg := multiscale_gram (fun i => (hT i).le) hw hA hE
  have hp := psi_positive T hT
  have hl := Real.log_le_log (by positivity : 0 < (2*Real.pi)^3/16*psi T) hg
  rw [Real.log_mul (by positivity) hp.ne',Real.log_div (by positivity) (by norm_num),Real.log_pow] at hl
  have h16 : Real.log (16:ℝ) = 2*Real.log 4 := by
    rw [show (16:ℝ) = 4^2 by norm_num,Real.log_pow]; norm_num
  rw [h16] at hl; norm_num at hl; linarith
end ArithCoh.Parshin.Horikawa
