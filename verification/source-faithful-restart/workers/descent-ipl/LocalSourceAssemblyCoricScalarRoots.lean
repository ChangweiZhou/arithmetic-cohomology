import LocalSourceAssemblyCoricSupport

/-!+# Actual scalar extension of the original coric zero/pole and critical data

Extend the retained global coefficient embedding ONCE to its genuine algebraic
closure, inside the SAME original PadicAlgCl. The complete root multiset of
every original polynomial is transported by that one extension. In particular,
one geometric pole and two distinct geometric zeros survive, with no assumption
that an independently chosen local zero/pole set has the right shape. The
original global strictly-critical values retain their nonzero root-of-unity
property, and the actual numerator/denominator degrees still agree at infinity.

The extension is not claimed to be a canonical geometric localization. Neither
the source core root-stack base-change nor identification of ALL local strictly
critical points is supplied here. This is actual scalar-extension algebra on
the original global coric functions, not a replacement local coric predicate.
UNVERIFIED draft; no compiler launched by this owner.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots

open NumberField Polynomial
open ActualOriginalAllLogDiagramVerticesFields
open ActualOriginalAllLogDiagramVerticesCore ActualOriginalAllLogDiagramVerticesCoric
open LocalSourceAssemblyCoricSupport

section Constants

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace (WholeField D))
local notation "F" => WholeField D
local notation "A" => AlgebraicClosure F
local notation "Ω" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)

private abbrev coefficientAlgebra : Algebra F Ω := (closureValue D w).toAlgebra

/-- One simultaneous extension of the ORIGINAL coefficient embedding, not a
separate choice per polynomial/root/label. No canonical source marking claimed. -/
def constantEmbedding : A →+* Ω := by
  letI : Algebra F Ω := coefficientAlgebra D w
  letI : Module.IsTorsionFree F A := DivisionSemiring.to_moduleIsTorsionFree
  letI : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift : A →ₐ[F] Ω).toRingHom

theorem constantEmbedding_constants (a : F) :
    constantEmbedding D w (algebraMap F A a) = closureValue D w a := by
  letI : Algebra F Ω := coefficientAlgebra D w
  letI : Module.IsTorsionFree F A := DivisionSemiring.to_moduleIsTorsionFree
  letI : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift : A →ₐ[F] Ω).commutes a

private theorem constantEmbedding_comp :
    (constantEmbedding D w).comp (algebraMap F A) = closureValue D w := by
  ext a
  exact constantEmbedding_constants D w a

/-- The actual root MULTISET is transported in full. New geometric zeros or
poles cannot appear outside this same algebraic-constant embedding. -/
theorem polynomialAt_roots (P : Polynomial F) :
    (P.map (algebraMap F A)).roots.map (constantEmbedding D w) =
      (polynomialAt D w P).roots := by
  have h := Polynomial.roots_map_of_injective_of_card_eq_natDegree
    (p := P.map (algebraMap F A)) (constantEmbedding D w).injective
    IsAlgClosed.card_roots_eq_natDegree
  simpa only [Polynomial.map_map, constantEmbedding_comp, polynomialAt] using h

/-- Every actual local root is the image of a root on the ORIGINAL algebraic
constant closure; this is derived from splitting there, not a local-source input. -/
theorem polynomialAt_root_iff (P : Polynomial F) (hP : P ≠ 0) (x : Ω) :
    (polynomialAt D w P).eval x = 0 ↔
      ∃ a : A, P.eval₂ (algebraMap F A) a = 0 ∧ constantEmbedding D w a = x := by
  have hA : P.map (algebraMap F A) ≠ 0 := Polynomial.map_ne_zero hP
  have hΩ : polynomialAt D w P ≠ 0 := Polynomial.map_ne_zero hP
  constructor
  · intro hx
    have hr := (Polynomial.mem_roots hΩ).mpr hx
    rw [← polynomialAt_roots D w P] at hr
    obtain ⟨a, ha, hax⟩ := Multiset.mem_map.mp hr
    exact ⟨a, by
      simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using
        Polynomial.isRoot_of_mem_roots ha, hax⟩
  · rintro ⟨a, ha, rfl⟩
    apply (Polynomial.mem_roots hΩ).mp
    rw [← polynomialAt_roots D w P]
    apply Multiset.mem_map.mpr
    refine ⟨a, ?_, rfl⟩
    apply (Polynomial.mem_roots hA).mpr
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map] using ha

/-- Values use the SAME coefficient extension as the full root transport. -/
theorem polynomialAt_eval (P : Polynomial F) (a : A) :
    (polynomialAt D w P).eval (constantEmbedding D w a) =
      constantEmbedding D w (P.eval₂ (algebraMap F A) a) := by
  have h := Polynomial.hom_eval₂ P (algebraMap F A) (constantEmbedding D w) a
  rw [constantEmbedding_comp] at h
  simpa only [polynomialAt, Polynomial.eval_map] using h.symm

end Constants

section CoricData

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
local notation "Ω" => PadicAlgCl (ActualNonarchPrimeStrip.prime D w)
local notation "A" => ConstantsClosure h27 D

theorem numeratorValue_map (f : CoreFunctions h27 D S) (a : A) :
    (numeratorAt h27 D S c w f).eval (constantEmbedding D w a) =
      constantEmbedding D w (numeratorValue h27 D S c f a) :=
  polynomialAt_eval D w (rationalCoordinate h27 D S c f).num a

theorem denominatorValue_map (f : CoreFunctions h27 D S) (a : A) :
    (denominatorAt h27 D S c w f).eval (constantEmbedding D w a) =
      constantEmbedding D w (denominatorValue h27 D S c f a) :=
  polynomialAt_eval D w (rationalCoordinate h27 D S c f).denom a

theorem finiteValue_map (f : CoreFunctions h27 D S) (a : A) :
    (numeratorAt h27 D S c w f).eval (constantEmbedding D w a) /
        (denominatorAt h27 D S c w f).eval (constantEmbedding D w a) =
      constantEmbedding D w
        (ActualOriginalAllLogDiagramVerticesCoric.finiteValue h27 D S c f a) := by
  rw [numeratorValue_map, denominatorValue_map]
  exact (map_div₀ (constantEmbedding D w) _ _).symm

/-- Avoiding the original missing cusp at infinity is preserved by the actual
coefficient map, without cancelling or renormalizing the rational function. -/
theorem cusp_degree_preserved {f : CoreFunctions h27 D S}
    (hf : avoidsCusp h27 D S c f) :
    (numeratorAt h27 D S c w f).natDegree =
      (denominatorAt h27 D S c w f).natDegree := by
  simpa only [avoidsCusp, numeratorAt, denominatorAt, polynomialAt,
    Polynomial.natDegree_map] using hf

/-- Exactly one pole among ALL actual local geometric coordinates, obtained
from the original one-pole condition and the complete root transport. -/
theorem onePole_preserved {f : CoreFunctions h27 D S}
    (hf : onePole h27 D S c f) :
    ∃ a : Ω, ∀ x : Ω, (denominatorAt h27 D S c w f).eval x = 0 ↔ x = a := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨constantEmbedding D w a, ?_⟩
  intro x
  change (polynomialAt D w (rationalCoordinate h27 D S c f).denom).eval x = 0 ↔ _
  rw [polynomialAt_root_iff D w _ (rationalCoordinate h27 D S c f).denom_ne_zero]
  constructor
  · rintro ⟨b, hb, hbx⟩
    have hba : b = a := (ha b).mp hb
    exact hbx.symm.trans (congrArg (constantEmbedding D w) hba)
  · intro hx
    exact ⟨a, (ha a).mpr rfl, hx.symm⟩

/-- The two distinct original zeros remain distinct in the SAME local closure. -/
theorem twoZeros_preserved {f : CoreFunctions h27 D S}
    (hf : twoZeros h27 D S c f) :
    ∃ a b : Ω, a ≠ b ∧ (numeratorAt h27 D S c w f).eval a = 0 ∧
      (numeratorAt h27 D S c w f).eval b = 0 := by
  obtain ⟨a, b, hab, ha, hb⟩ := hf
  refine ⟨constantEmbedding D w a, constantEmbedding D w b,
    fun he => hab ((constantEmbedding D w).injective he), ?_, ?_⟩
  · rw [numeratorValue_map, ha, map_zero]
  · rw [numeratorValue_map, hb, map_zero]

/-- The ORIGINAL strictly-critical values have the actual local nonzero
root-of-unity property. This does not classify new local stabilizer points. -/
theorem criticalValues_preserved {f : CoreFunctions h27 D S}
    (hf : KappaCoric h27 D S c f) (a : A)
    (ha : strictlyCritical h27 D S c a) :
    (numeratorAt h27 D S c w f).eval (constantEmbedding D w a) ≠ 0 ∧
      (denominatorAt h27 D S c w f).eval (constantEmbedding D w a) ≠ 0 ∧
      IsOfFinOrder
        ((numeratorAt h27 D S c w f).eval (constantEmbedding D w a) /
          (denominatorAt h27 D S c w f).eval (constantEmbedding D w a)) := by
  obtain ⟨hn, hd, hv⟩ := hf.2.2.2 a ha
  refine ⟨?_, ?_, ?_⟩
  · rw [numeratorValue_map]
    exact fun h => hn ((constantEmbedding D w).injective (h.trans (map_zero _).symm))
  · rw [denominatorValue_map]
    exact fun h => hd ((constantEmbedding D w).injective (h.trans (map_zero _).symm))
  · rw [finiteValue_map]
    obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp hv
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    rw [← map_pow, hp, map_one]

end CoricData
end Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.constantEmbedding_constants
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.polynomialAt_roots
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.polynomialAt_root_iff
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.polynomialAt_eval
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.finiteValue_map
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.cusp_degree_preserved
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.onePole_preserved
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.twoZeros_preserved
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoricScalarRoots.criticalValues_preserved
