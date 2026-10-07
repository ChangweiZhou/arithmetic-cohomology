module
public import RequestProject.Parshin.PrymUniversal.FourMatrix
public import RequestProject.Parshin.PrymUniversal.Stabilization
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymUniversal
variable {R : Type*} [CommRing R]

theorem AtMostTwo.reindex {N M : ℕ} {a : Fin N → R} (h : AtMostTwo a) (e : Fin M ≃ Fin N) :
    AtMostTwo (a ∘ e) := by
  intro i j k hij hik hjk he
  exact h (e i) (e j) (e k) (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk) he

def genusCoordinates (g : ℕ) (hg : 3≤g) (a : Fin (2*g+2) → R) : Fin (2*g-6+8) → R :=
  a ∘ finCongr (by omega)

/-- The arbitrary-cutoff theorem specializes to every hyperelliptic
Prym polynomial model of genus at least three. -/
theorem genus_four_surjective [IsLocalRing R] (g : ℕ) (hg : 3≤g) (a : Fin (2*g+2) → R)
    (h : AtMostTwo (IsLocalRing.residue R ∘ a)) :
    Function.Surjective (Matrix.fromBlocks (fourFinMatrix (2*g-6) (genusCoordinates g hg a)) 0 0
      (1 : Matrix (Fin (g-2)) (Fin (g-2)) R)).mulVec := by
  apply four_with_odd_surjective
  exact h.reindex (finCongr (by omega))

theorem genus_target_dimension (g : ℕ) (hg : 3≤g) :
    Fintype.card (Fin (2*g-6+5) ⊕ Fin (g-2))=3*g-3 := by
  simp only [Fintype.card_sum,Fintype.card_fin]
  omega

/-- Geometric transport asks for the actual products of chosen source
sections and a target frame. It never asks for the conclusion as an input,
and does not identify compressed generators with the entire Sym² source. -/
theorem realized_four_surjective [IsLocalRing R]
    {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (t k : ℕ) (a : Fin (t+8) → R) (h : AtMostTwo (IsLocalRing.residue R ∘ a))
    (mu : V →ₗ[R] W)
    (products : (Fin (Fintype.card (FourIndex t)) ⊕ Fin k → R) →ₗ[R] V)
    (target : W ≃ₗ[R] (Fin (t+5) ⊕ Fin k → R))
    (hframe : ∀ v, target (mu (products v))=
      (Matrix.fromBlocks (fourFinMatrix t a) 0 0 (1 : Matrix (Fin k) (Fin k) R)).mulVec v) :
    Function.Surjective mu := by
  intro w
  obtain ⟨v,hv⟩ := four_with_odd_surjective t k a h (target w)
  exact ⟨products v,target.injective ((hframe v).trans hv)⟩
end ArithCoh.Parshin.PrymUniversal
