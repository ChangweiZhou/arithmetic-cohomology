module

public import RequestProject.Archimedean.PolynomialJacobian
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Topology.Algebra.Module.Equiv

/-!
# Actual complementary coordinates of a submersive presentation

The free coordinates are precisely the complement of the image of the
presentation's injective distinguished-variable map. The coordinate splitting
retains the actual selected inclusion used in the polynomial Jacobian proof.
The dimension-one specialization requires the actual presentation dimension.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Archimedean

variable {R S ι σ : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

/-- Variables not selected by the presentation's Jacobian minor. -/
abbrev PresentationComplement (P : Algebra.PreSubmersivePresentation R S ι σ) :=
  ↥((Set.range P.map)ᶜ : Set ι)

instance presentationComplementFintype (P : Algebra.PreSubmersivePresentation R S ι σ) :
    Fintype (PresentationComplement P) := Fintype.ofFinite _

/-- Split the actual variable index set, placing free coordinates first. -/
def presentationIndexEquiv (P : Algebra.PreSubmersivePresentation R S ι σ) :
    PresentationComplement P ⊕ σ ≃ ι := by
  classical
  exact (Equiv.sumComm _ _).trans
    (((Equiv.ofInjective P.map P.map_inj).sumCongr (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range P.map)))

@[simp]
theorem presentationIndexEquiv_inl (P : Algebra.PreSubmersivePresentation R S ι σ)
    (i : PresentationComplement P) : presentationIndexEquiv P (Sum.inl i) = i.val := rfl

@[simp]
theorem presentationIndexEquiv_inr (P : Algebra.PreSubmersivePresentation R S ι σ)
    (j : σ) : presentationIndexEquiv P (Sum.inr j) = P.map j := rfl

/-- The actual coordinate-space splitting into free and distinguished variables. -/
def presentationCoordinateSplit (P : Algebra.PreSubmersivePresentation R S ι σ) :
    (ι → ℂ) ≃L[ℂ] ((PresentationComplement P → ℂ) × (σ → ℂ)) :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : ι => ℂ) (presentationIndexEquiv P)).symm.trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (PresentationComplement P) σ (fun _ => ℂ))

@[simp]
theorem presentationCoordinateSplit_fst (P : Algebra.PreSubmersivePresentation R S ι σ)
    (z : ι → ℂ) (i : PresentationComplement P) :
    (presentationCoordinateSplit P z).1 i = z i.val := rfl

@[simp]
theorem presentationCoordinateSplit_snd (P : Algebra.PreSubmersivePresentation R S ι σ)
    (z : ι → ℂ) (j : σ) :
    (presentationCoordinateSplit P z).2 j = z (P.map j) := rfl

@[simp]
theorem presentationCoordinateSplit_symm_complement
    (P : Algebra.PreSubmersivePresentation R S ι σ)
    (u : PresentationComplement P → ℂ) (v : σ → ℂ) (i : PresentationComplement P) :
    (presentationCoordinateSplit P).symm (u, v) i.val = u i := by
  exact congrArg (fun w => w.1 i) ((presentationCoordinateSplit P).apply_symm_apply (u, v))

@[simp]
theorem presentationCoordinateSplit_symm_selected
    (P : Algebra.PreSubmersivePresentation R S ι σ)
    (u : PresentationComplement P → ℂ) (v : σ → ℂ) (j : σ) :
    (presentationCoordinateSplit P).symm (u, v) (P.map j) = v j := by
  exact congrArg (fun w => w.2 j) ((presentationCoordinateSplit P).apply_symm_apply (u, v))

theorem coordinateInclusion_apply_selected
    (P : Algebra.PreSubmersivePresentation R S ι σ) (v : σ → ℂ) (j : σ) :
    coordinateInclusion P.map v (P.map j) = v j := by
  classical
  simp [coordinateInclusion, Pi.single_apply, P.map_inj.eq_iff]

theorem coordinateInclusion_apply_complement
    (P : Algebra.PreSubmersivePresentation R S ι σ) (v : σ → ℂ)
    (i : PresentationComplement P) : coordinateInclusion P.map v i.val = 0 := by
  classical
  have hi : ∀ j, P.map j ≠ i.val := fun j h => i.property ⟨j, h⟩
  simp [coordinateInclusion, Pi.single_apply, hi, Ne.symm]

/-- The split's distinguished directions are exactly the accepted coordinate inclusion. -/
theorem presentationCoordinateSplit_symm_inr
    (P : Algebra.PreSubmersivePresentation R S ι σ) (v : σ → ℂ) :
    (presentationCoordinateSplit P).symm (0, v) = coordinateInclusion P.map v := by
  apply (presentationCoordinateSplit P).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    exact (coordinateInclusion_apply_complement P v i).symm
  · funext j
    exact (coordinateInclusion_apply_selected P v j).symm

/-- The free index set has the actual presentation dimension. -/
theorem presentationComplement_card (P : Algebra.PreSubmersivePresentation R S ι σ) :
    Nat.card (PresentationComplement P) = P.dimension := by
  classical
  simp only [PresentationComplement, Nat.card_eq_fintype_card,
    Fintype.card_compl_set, Algebra.Presentation.dimension,
    Set.card_range_of_injective P.map_inj]

/-- Reindex free variables only after supplying the actual dimension equality. -/
def presentationComplementEquivFin (P : Algebra.PreSubmersivePresentation R S ι σ)
    {n : ℕ} (h : P.dimension = n) : PresentationComplement P ≃ Fin n :=
  Finite.equivFinOfCardEq ((presentationComplement_card P).trans h)

/-- The corresponding actual finite-index splitting. -/
def presentationIndexFinEquiv (P : Algebra.PreSubmersivePresentation R S ι σ)
    {n : ℕ} (h : P.dimension = n) : σ ⊕ Fin n ≃ ι :=
  ((Equiv.refl σ).sumCongr (presentationComplementEquivFin P h).symm).trans
    ((Equiv.sumComm _ _).trans (presentationIndexEquiv P))

/-- A genuine one-dimensional free coordinate space is continuously linearly equivalent to ℂ. -/
def presentationComplementLine (P : Algebra.PreSubmersivePresentation R S ι σ)
    (h : P.dimension = 1) : (PresentationComplement P → ℂ) ≃L[ℂ] ℂ :=
  (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : Fin 1 => ℂ)
    (presentationComplementEquivFin P h)).trans
      (ContinuousLinearEquiv.piUnique ℂ (fun _ : Fin 1 => ℂ))

end ArithCoh.Archimedean
