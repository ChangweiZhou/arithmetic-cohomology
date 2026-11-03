import RequestProject.Parshin.PicardXLB2.FiniteNormalization

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB2
open MvPolynomial
variable (R : Type*) [CommRing R]

/-- z,q,y,w, with w the explicitly adjoined inverse of C. -/
def coverC (alpha beta : R) : MvPolynomial (Fin 4) R :=
  (1-X 1^2)*(X 0^2+C alpha*X 0+C beta)

def localizedCoverRelations (alpha beta s : R) : Fin 3 → MvPolynomial (Fin 4) R :=
  ![X 0*X 1-C (s^3),X 2^3-X 0^2*coverC R alpha beta,
    coverC R alpha beta*X 3-1]

def localizedCoverIdeal (alpha beta s : R) : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span (Set.range (localizedCoverRelations R alpha beta s))

abbrev LocalizedCover (alpha beta s : R) :=
  MvPolynomial (Fin 4) R ⧸ localizedCoverIdeal R alpha beta s

def coverCoordinate (alpha beta s : R) (i : Fin 4) : LocalizedCover R alpha beta s :=
  Ideal.Quotient.mk _ (X i)

def coverUnitValue (alpha beta s : R) : LocalizedCover R alpha beta s :=
  Ideal.Quotient.mk _ (coverC R alpha beta)

lemma localized_cover_relation_zero (alpha beta s : R) (i : Fin 3) :
    Ideal.Quotient.mk (localizedCoverIdeal R alpha beta s)
      (localizedCoverRelations R alpha beta s i)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

lemma localized_cover_equations (alpha beta s : R) :
    coverCoordinate R alpha beta s 0*coverCoordinate R alpha beta s 1=
      algebraMap R _ (s^3) ∧
    coverCoordinate R alpha beta s 2^3=
      coverCoordinate R alpha beta s 0^2*coverUnitValue R alpha beta s ∧
    coverUnitValue R alpha beta s*coverCoordinate R alpha beta s 3=1 := by
  refine ⟨?_,?_,?_⟩
  all_goals apply sub_eq_zero.mp
  · simpa [localizedCoverRelations,coverCoordinate] using localized_cover_relation_zero R alpha beta s 0
  · simpa [localizedCoverRelations,coverCoordinate,coverUnitValue] using localized_cover_relation_zero R alpha beta s 1
  · simpa [localizedCoverRelations,coverCoordinate,coverUnitValue] using localized_cover_relation_zero R alpha beta s 2

/-- The inverse in the actual cover quotient, not a hypothesis on a later model. -/
def coverUnit (alpha beta s : R) : (LocalizedCover R alpha beta s)ˣ where
  val := coverUnitValue R alpha beta s
  inv := coverCoordinate R alpha beta s 3
  val_inv := (localized_cover_equations R alpha beta s).2.2
  inv_val := by rw [mul_comm];exact (localized_cover_equations R alpha beta s).2.2

/-- Concrete finite candidate over the actual cover presentation B_C. -/
abbrev CandidateNormalization (alpha beta s : R) :=
  NormalizationAlgebra (coverCoordinate R alpha beta s 0)
    (coverCoordinate R alpha beta s 1) (coverCoordinate R alpha beta s 2)
    (algebraMap R _ s) (coverUnit R alpha beta s)

def coverToNormalization (alpha beta s : R) :
    LocalizedCover R alpha beta s →+* CandidateNormalization R alpha beta s :=
  algebraMap _ _

/-- The explicit B_C-to-N morphism makes N a finite B_C-module. -/
theorem cover_to_normalization_finite (alpha beta s : R) :
    Module.Finite (LocalizedCover R alpha beta s) (CandidateNormalization R alpha beta s) :=
  normalization_finite _ _ _ _ _

/-- Evaluates the actual inverted-C cover presentation at any admissible tuple. -/
def localizedCoverLift {S : Type*} [CommRing S] (f : R →+* S)
    (alpha beta s : R) (z q y w : S)
    (hb : z*q=f (s^3))
    (hy : y^3=z^2*nodeUnit z q (f alpha) (f beta))
    (hw : nodeUnit z q (f alpha) (f beta)*w=1) :
    LocalizedCover R alpha beta s →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom f ![z,q,y,w]) (by
    have hi : localizedCoverIdeal R alpha beta s ≤
        RingHom.ker (eval₂Hom f ![z,q,y,w]) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      fin_cases i
      · simpa [localizedCoverRelations] using sub_eq_zero.mpr hb
      · simpa [localizedCoverRelations,coverC,nodeUnit] using sub_eq_zero.mpr hy
      · simpa [localizedCoverRelations,coverC,nodeUnit] using sub_eq_zero.mpr hw
    exact fun _ h => RingHom.mem_ker.mp (hi h))

end ArithCoh.Parshin.PicardXLB2
