import RequestProject.Parshin.PicardDelignePetri.CompactFamily

/-! Three positive archimedean norms and the existing determinant-degree
identities. Actual families, sections and metrized line identifications
remain required geometric producers. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DeligneThreeNorms

def threeNormProfile (Q P S delta : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.log (Q x)-Real.log (P x)-Real.log (S x)/3-3*delta x

lemma three_norm_degree (w h₂ h d delta Q P S : ℝ)
    (hpetri : h₂-4*h=2*d-Real.log P)
    (hdeligne : w=h₂-h+Real.log Q)
    (hsigma : 9*h=3*d-Real.log S) :
    w-3*(d+delta)=Real.log Q-Real.log P-Real.log S/3-3*delta :=
  PicardDelignePetri.exact_defect _ _ _ _ _ _ _ _ hpetri hdeligne hsigma

/-- Positive continuous norms on the same compact smooth family suffice.
Continuity of a supplied geometric norm is a hypothesis, not a torsion theorem. -/
theorem three_norm_uniform_bound {ι : Type*} (Q P S delta : ℝ → ℝ)
    (hQ : ContinuousOn Q (Set.Icc (0:ℝ) 1))
    (hq : ∀ x∈Set.Icc (0:ℝ) 1,0<Q x)
    (hP : ContinuousOn P (Set.Icc (0:ℝ) 1))
    (hp : ∀ x∈Set.Icc (0:ℝ) 1,0<P x)
    (hS : ContinuousOn S (Set.Icc (0:ℝ) 1))
    (hs : ∀ x∈Set.Icc (0:ℝ) 1,0<S x)
    (hd : ContinuousOn delta (Set.Icc (0:ℝ) 1))
    (e w h₂ h d : ι → ℝ) (he : ∀ i,e i∈Set.Icc (0:ℝ) 1)
    (hpetri : ∀ i,h₂ i-4*h i=2*d i-Real.log (P (e i)))
    (hdeligne : ∀ i,w i=h₂ i-h i+Real.log (Q (e i)))
    (hsigma : ∀ i,9*h i=3*d i-Real.log (S (e i))) :
    ∃ K : ℝ,∀ i,|w i-3*(d i+delta (e i))|≤K :=
  PicardDelignePetri.uniform_defect_bound (fun x=>Real.log (Q x)) P S delta
    (hQ.log (fun x hx=>(hq x hx).ne')) hP hS hd hp hs
    e w h₂ h d he hpetri hdeligne hsigma
end ArithCoh.Parshin.DeligneThreeNorms
