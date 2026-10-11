import RequestProject.Parshin.PicardInvariantNormalization.CompletedCover
import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardNormalizationClosure
open MvPowerSeries PicardToricIntegration FermatTameNormalization
variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Nonzero formal branch parameter in the actual reduced node quotient. -/
lemma specialV_nonzero : seriesV (0:R) ≠ 0 := by
  intro h
  have hm : X (1:Fin 2) ∈ Ideal.span {seriesNodeEquation (0:R)} :=
    Ideal.Quotient.eq_zero_iff_mem.mp h
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton'.mp hm
  have hd : (X (0:Fin 2):BivariateSeries R) ∣ X 1 := by
    refine ⟨X 1*a,?_⟩
    simpa [seriesNodeEquation, mul_assoc, mul_comm, mul_left_comm] using ha.symm
  have hc := (X_dvd_iff).mp hd (Finsupp.single (1:Fin 2) 1) (by simp)
  simpa using hc

abbrev SpecialBase (R : Type*) [CommRing R] := SeriesNode ((0:R)^3)
lemma specialV_nonzero_at (s:R) (hs:s=0) : seriesV s ≠ 0 := by
  subst s
  exact specialV_nonzero
lemma specialBaseV_nonzero : seriesV ((0:R)^3) ≠ 0 :=
  specialV_nonzero_at _ (zero_pow (by decide : (3:ℕ) ≠ 0))
local instance : Nontrivial (SpecialBase R) := nontrivial_of_ne _ _ specialBaseV_nonzero
local instance : MulAction (SpecialBase R) (SpecialBase R) := Monoid.toMulAction _
local instance : Module (SpecialBase R) (SpecialBase R) := Semiring.toModule

abbrev SpecialCover (R : Type*) [CommRing R] :=
  KummerAlgebra (SpecialBase R) 3 (seriesU ((0:R)^3)^2)
def specialRoot : SpecialCover R := kummerRoot (SpecialBase R) 3 (seriesU ((0:R)^3)^2)
def specialDefect : SpecialCover R :=
  algebraMap (SpecialBase R) (SpecialCover R) (seriesV ((0:R)^3))*specialRoot

/-- The monic basis proves q*y is genuinely nonzero before normalization. -/
theorem specialDefect_nonzero : specialDefect (R:=R) ≠ 0 := by
  let b := kummerBasis (SpecialBase R) 3 (seriesU ((0:R)^3)^2) (by decide)
  have hb : specialRoot (R:=R) = b (1:Fin 3) := by simp [b,specialRoot]
  intro hz
  have hh := congrArg (fun x => b.repr x (1:Fin 3)) hz
  simp only [specialDefect, hb, ←Algebra.smul_def, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero,
    Finsupp.zero_apply] at hh
  exact specialBaseV_nonzero hh

/-- Nilpotence reflects the nonreduced special fibre of the unnormalized cover. -/
theorem specialDefect_cube : specialDefect (R:=R)^3 = 0 := by
  have hn : seriesU ((0:R)^3)*seriesV ((0:R)^3)=0 := by
    exact (series_node_relation ((0:R)^3)).trans
      ((congrArg (algebraMap R _) (zero_pow (by decide : (3:ℕ) ≠ 0))).trans (map_zero _))
  rw [specialDefect, mul_pow]
  change (algebraMap (SpecialBase R) (SpecialCover R) (seriesV ((0:R)^3)))^3 *
    (kummerRoot (SpecialBase R) 3 (seriesU ((0:R)^3)^2))^3 = 0
  rw [kummerRoot_pow, ←map_pow, ←map_mul]
  have he : seriesV ((0:R)^3)^3*seriesU ((0:R)^3)^2=0 := by
    calc
      _ = (seriesU ((0:R)^3)*seriesV ((0:R)^3))^2*seriesV ((0:R)^3) := by ring
      _ = 0 := by rw [hn]; simp
  rw [he,map_zero]

def specialMap : SpecialCover R →+* SeriesNode (0:R) :=
  AdjoinRoot.lift (completedBaseMap (0:R)) (seriesU (0:R)^2) (by
    simp only [kummerPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_pow, completedBaseMap_U]
    ring)

/-- The actual homomorphism kills the nonzero source element. -/
theorem specialMap_defect : specialMap (specialDefect (R:=R))=0 := by
  simp only [specialDefect, specialRoot, kummerRoot, specialMap, map_mul, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.lift_of, AdjoinRoot.lift_root, completedBaseMap_V]
  have hn : seriesU (0:R)*seriesV (0:R)=0 := by simpa using series_node_relation (0:R)
  calc
    _ = (seriesU (0:R)*seriesV (0:R))^2*seriesV (0:R) := by ring
    _ = 0 := by rw [hn];simp

/-- Regression preventing a proof of normalization via special-fibre injection. -/
theorem specialMap_not_injective : ¬Function.Injective (specialMap (R:=R)) := by
  intro h
  exact specialDefect_nonzero (h (specialMap_defect.trans (map_zero specialMap).symm))
end ArithCoh.Parshin.PicardNormalizationClosure
