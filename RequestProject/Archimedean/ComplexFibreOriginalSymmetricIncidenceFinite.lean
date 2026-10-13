import RequestProject.Archimedean.ComplexFibreOriginalSymmetricIncidenceImage
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleFinite
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleSwapDescent
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSurjective
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Faltings symmetric-square: the SCHEMATIC universal incidence is finite over Q

The earlier source constructs the true ordered two-point scheme D₂ over
B=X_ℂ×_ℂX_ℂ, the symmetric candidate q:B→Q, and the finite incidence
map h:D₂→X_ℂ×Q.  Its SCHEME-THEORETIC image Z=(ker h).subscheme
is a genuine closed subscheme with a canonical map e:D₂→Z surjective
on all scheme points (under original smoothness).

The first still missing relative producer was not a new quotient or a
pointwise incidence definition: it was FINITENESS of the ACTUAL Z→Q.

Here the geometric fibres are proved to have at most TWO points:
choose b∈B above a given y∈Q using the actual original q-surjectivity.
Every z∈Z over y lifts to d∈D₂, and the original D₂ support theorem
forces d to lie on one of the two real tautological sections at b'=d.B.
Since q(b')=q(b), the genuine prime-spectrum orbit theorem gives
b'=b or b'=τ_B(b). On the swapped branch, the genuine original
section-swap equalities and invariant e identify the image with the
same TWO incidence points at b. This works at nonclosed points
and does not discard the nonreduced collision scheme.

Properness of Z→Q follows from its actual closed immersion into the
base change of the original proper curve. The pinned Zariski-main
criterion (proper + locally quasi-finite => finite) then proves
Z→Q finite. No flatness or rank-2 local freeness is inferred:
the next leaf is to identify the schematic image ideal with the
original invariant Cartesian product ideal and prove Cartier,
flatness and exact rank two, especially on the diagonal.

Source-only candidate U, no Lean/Lake/CI/kernel run.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The genuine scheme-theoretic image Z of the original ordered
universal double has its ACTUAL parameter morphism to Q. -/
noncomputable def complexFibreOriginalSymmetricIncidenceImageToParameters :
    complexFibreOriginalSymmetricIncidenceImage C σ ⟶
      complexFibreOriginalSymmetricGluedScheme C σ :=
  complexFibreOriginalSymmetricIncidenceImageImmersion C σ ≫
    pullback.snd (complexFibreMap C σ)
      (complexFibreOriginalSymmetricGluedToBase C σ)

/-- The original D₂→Z factor preserves the EXACT quotient parameter q
as a scheme-morphism equality, including nilpotent fibres. -/
theorem complexFibreOriginalDoubleIncidenceImage_parameter_fac :
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ ≫
      complexFibreOriginalSymmetricIncidenceImageToParameters C σ =
    complexFibreOriginalOrderedDoubleToSymmetric C σ := by
  change
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ ≫
      (complexFibreOriginalSymmetricIncidenceImageImmersion C σ ≫
        pullback.snd (complexFibreMap C σ)
          (complexFibreOriginalSymmetricGluedToBase C σ)) =
      complexFibreOriginalOrderedDoubleToSymmetric C σ
  rw [← Category.assoc,
    complexFibreOriginalDoubleToSymmetricIncidenceImage_fac C σ,
    complexFibreOriginalDoubleToSymmetricIncidence_second C σ]

/-- The ORIGINAL schematic incidence image is proper over the actual
symmetric parameter Q. It is a closed subscheme of the pullback of the
actual proper complex curve, so properness follows by composition. -/
theorem complexFibreOriginalSymmetricIncidenceImageToParameters_isProper :
    IsProper (complexFibreOriginalSymmetricIncidenceImageToParameters C σ) := by
  letI : IsProper (complexFibreMap C σ) :=
    complexFibreMap_isProper C σ
  let j := complexFibreOriginalSymmetricIncidenceImageImmersion C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalSymmetricIncidenceImageImmersion_isClosed C σ
  change IsProper (j ≫
    pullback.snd (complexFibreMap C σ)
      (complexFibreOriginalSymmetricGluedToBase C σ))
  infer_instance

/-- The ORIGINAL map e:D₂→Z to the true schematic image is invariant
under the actual doubled-point transposition τ_D.
The equality is deduced by cancelling the genuine closed immersion
Z→X_ℂ×Q, not assumed merely on underlying sets. -/
theorem complexFibreOriginalDoubleToIncidenceImage_swap :
    complexFibreOriginalOrderedDoubleSchemeSwap C σ ≫
      complexFibreOriginalDoubleToSymmetricIncidenceImage C σ =
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ := by
  let e := complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
  let j := complexFibreOriginalSymmetricIncidenceImageImmersion C σ
  let h := complexFibreOriginalDoubleToSymmetricIncidence C σ
  let τ := complexFibreOriginalOrderedDoubleSchemeSwap C σ
  letI : IsClosedImmersion j :=
    complexFibreOriginalSymmetricIncidenceImageImmersion_isClosed C σ
  apply (cancel_mono j).1
  calc
    (τ ≫ e) ≫ j = τ ≫ (e ≫ j) := by rw [Category.assoc]
    _ = τ ≫ h := by rw [complexFibreOriginalDoubleToSymmetricIncidenceImage_fac C σ]
    _ = h := complexFibreOriginalDoubleToSymmetricIncidence_swap C σ
    _ = e ≫ j := (complexFibreOriginalDoubleToSymmetricIncidenceImage_fac C σ).symm

/-- The two original incidence sections are exchanged by the TRUE
parameter transposition after passing to the SAME schematic image Z,
with no phase factor, reduced-support replacement or quotient axiom. -/
theorem complexFibreOriginalIncidenceImage_first_swap
    (b : complexFibreOriginalOrderedPairBase C σ) :
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
      (complexFibreOriginalOrderedDoubleFirstSection C σ
        (complexFibreOriginalOrderedPairSwap C σ b)) =
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
      (complexFibreOriginalOrderedDoubleSecondSection C σ b) := by
  have h := congrArg
    (fun m : complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedDoubleScheme C σ =>
        (m ≫ complexFibreOriginalDoubleToSymmetricIncidenceImage C σ) b)
    (complexFibreOriginalOrderedDoubleFirstSection_swap C σ)
  simpa only [Scheme.Hom.comp_apply,
    complexFibreOriginalDoubleToIncidenceImage_swap C σ] using h

theorem complexFibreOriginalIncidenceImage_second_swap
    (b : complexFibreOriginalOrderedPairBase C σ) :
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
      (complexFibreOriginalOrderedDoubleSecondSection C σ
        (complexFibreOriginalOrderedPairSwap C σ b)) =
    complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
      (complexFibreOriginalOrderedDoubleFirstSection C σ b) := by
  have h := congrArg
    (fun m : complexFibreOriginalOrderedPairBase C σ ⟶
      complexFibreOriginalOrderedDoubleScheme C σ =>
        (m ≫ complexFibreOriginalDoubleToSymmetricIncidenceImage C σ) b)
    (complexFibreOriginalOrderedDoubleSecondSection_swap C σ)
  simpa only [Scheme.Hom.comp_apply,
    complexFibreOriginalDoubleToIncidenceImage_swap C σ] using h

/-- Every actual fibre of the SCHEMATIC incidence Z→Q is supported
on at most the TWO images of the original tautological sections
over ANY chosen original ordered representative b of y.

Unlike the ordered family D₂→B, Z→Q is not presumed finite here:
fibre-finiteness follows from original q-fibre ORBITS, the
scheme-theoretic-image point-surjectivity, and the actual
swapped tautological section laws. -/
theorem complexFibreOriginalSymmetricIncidenceImage_fibre_subset_two
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ) :
    let q := complexFibreOriginalGlobalSymmetricQuotient C σ
    let e := complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
    let s₁ := complexFibreOriginalOrderedDoubleFirstSection C σ
    let s₂ := complexFibreOriginalOrderedDoubleSecondSection C σ
    ((complexFibreOriginalSymmetricIncidenceImageToParameters C σ) ⁻¹'
      {q b}) ⊆ {e (s₁ b), e (s₂ b)} := by
  intro z hz
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let e := complexFibreOriginalDoubleToSymmetricIncidenceImage C σ
  let d := complexFibreOriginalOrderedDoubleToParameters C σ
  let τ := complexFibreOriginalOrderedPairSwap C σ
  let s₁ := complexFibreOriginalOrderedDoubleFirstSection C σ
  let s₂ := complexFibreOriginalOrderedDoubleSecondSection C σ
  obtain ⟨w, hw⟩ :=
    (complexFibreOriginalDoubleToSymmetricIncidenceImage_surjective
      C σ hSmooth) z
  let b' := d w
  have hParam : q b' = q b := by
    have hf := congrArg
      (fun m : complexFibreOriginalOrderedDoubleScheme C σ ⟶
        complexFibreOriginalSymmetricGluedScheme C σ => m w)
      (complexFibreOriginalDoubleIncidenceImage_parameter_fac C σ)
    have hz' : (complexFibreOriginalSymmetricIncidenceImageToParameters
      C σ) z = q b := hz
    calc
      q b' = (complexFibreOriginalOrderedDoubleToSymmetric C σ) w := rfl
      _ = (complexFibreOriginalSymmetricIncidenceImageToParameters C σ)
            (e w) := by
              simpa only [Scheme.Hom.comp_apply] using hf.symm
      _ = (complexFibreOriginalSymmetricIncidenceImageToParameters C σ) z :=
            by rw [hw]
      _ = q b := hz'
  have hSections : w = s₁ b' ∨ w = s₂ b' := by
    have hh := complexFibreOriginalOrderedDouble_fibre_subset_two_sections
      C σ b' (show w ∈ d ⁻¹' ({b'} :
        Set (complexFibreOriginalOrderedPairBase C σ)) by rfl)
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hh
  rcases complexFibreOriginalGlobalSymmetricQuotient_fibreOrbit
      C σ b' b hParam with hb | hb
  · subst b'
    rcases hSections with h | h
    · exact Or.inl (by rw [← hw, h])
    · exact Or.inr (by rw [← hw, h])
  · rcases hSections with h | h
    · have : e w = e (s₂ b) := by
        rw [h, hb]
        exact complexFibreOriginalIncidenceImage_first_swap C σ b
      exact Or.inr (by rw [← hw]; exact this)
    · have : e w = e (s₁ b) := by
        rw [h, hb]
        exact complexFibreOriginalIncidenceImage_second_swap C σ b
      exact Or.inl (by rw [← hw]; exact this)

/-- The true schematic universal incidence has FINITE fibres
over ALL points of the original symmetric parameter, derived
from the geometric two-section support rather than any assumed
rank-two module or a formal polynomial quadratic model. -/
theorem complexFibreOriginalSymmetricIncidenceImage_finiteFibres
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    ∀ y : complexFibreOriginalSymmetricGluedScheme C σ,
      (((complexFibreOriginalSymmetricIncidenceImageToParameters C σ) ⁻¹'
        {y}) : Set (complexFibreOriginalSymmetricIncidenceImage C σ)).Finite := by
  intro y
  obtain ⟨b,hb⟩ :=
    (complexFibreOriginalGlobalSymmetricQuotient_surjective C σ) y
  rw [← hb]
  exact (Set.finite_insert _ (Set.finite_singleton _)).subset
    (complexFibreOriginalSymmetricIncidenceImage_fibre_subset_two
      C σ hSmooth b)

/-- This is a genuine new GEOMETRIC terminal producer:
the original scheme-theoretic universal symmetric incidence
Z⊂X_ℂ×Q is FINITE over Q, because it is proper and has
finite topological fibres. The pinned proper/quasi-finite
criterion proves finiteness.

No claim is made that Z is flat over Q or has locally
free pushforward of rank two: those require the
unresolved local invariant-ideal and diagonal analysis. -/
theorem complexFibreOriginalSymmetricIncidenceImageToParameters_isFinite
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    IsFinite (complexFibreOriginalSymmetricIncidenceImageToParameters C σ) := by
  let f := complexFibreOriginalSymmetricIncidenceImageToParameters C σ
  letI : IsProper f :=
    complexFibreOriginalSymmetricIncidenceImageToParameters_isProper C σ
  letI : LocallyQuasiFinite f :=
    LocallyQuasiFinite.of_finite_preimage_singleton f
      (complexFibreOriginalSymmetricIncidenceImage_finiteFibres C σ hSmooth)
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end ArithCoh.Archimedean
