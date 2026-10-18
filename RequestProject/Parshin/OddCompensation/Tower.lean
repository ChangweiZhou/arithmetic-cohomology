/- Monic quotient construction adapted from the repository's concurrent
DoubleConicSections/Tower development. No stable/Hodge identification is imported. -/
module
public import RequestProject.Parshin.OddCompensation.Charts
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.AlgebraTower
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OddCompensation.Tower
open Polynomial
variable {B : Type*} [CommRing B]
def uEquation (x z : B) : B[X] := X^2-C (x^4+z^4)
abbrev URing (x z : B) := AdjoinRoot (uEquation x z)
def yEquation (a x z : B) : (URing x z)[X] :=
  X^2-C (AdjoinRoot.of (uEquation x z) (x*z)-
    AdjoinRoot.of (uEquation x z) a*AdjoinRoot.root (uEquation x z))
abbrev CoordinateRing (a x z : B) := AdjoinRoot (yEquation a x z)
def u (a x z : B) : CoordinateRing a x z :=
  AdjoinRoot.of (yEquation a x z) (AdjoinRoot.root (uEquation x z))
def y (a x z : B) : CoordinateRing a x z := AdjoinRoot.root (yEquation a x z)
lemma uEquation_monic (x z : B) : (uEquation x z).Monic := by unfold uEquation; monicity!
lemma yEquation_monic (a x z : B) : (yEquation a x z).Monic := by unfold yEquation; monicity!
lemma u_relation (a x z : B) :
    u a x z ^2=algebraMap B (CoordinateRing a x z) (x^4+z^4) := by
  have hh := AdjoinRoot.eval₂_root (uEquation x z)
  simp only [uEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at hh
  have he := congrArg (AdjoinRoot.of (yEquation a x z)) (sub_eq_zero.mp hh)
  simpa [u,AdjoinRoot.algebraMap_eq',map_pow] using he
lemma y_relation (a x z : B) : y a x z ^2=
    algebraMap B (CoordinateRing a x z) (x*z)-
      algebraMap B (CoordinateRing a x z) a*u a x z := by
  have hh := AdjoinRoot.eval₂_root (yEquation a x z)
  simp only [yEquation,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] at hh
  simpa [u,y,AdjoinRoot.algebraMap_eq',map_sub,map_mul] using sub_eq_zero.mp hh

/-- A basis derived from the two actual monic quotient rings. -/
def towerBasis (a x z : B) :
    Module.Basis (Fin (uEquation x z).natDegree × Fin (yEquation a x z).natDegree)
      B (CoordinateRing a x z) :=
  (AdjoinRoot.powerBasis' (uEquation_monic x z)).basis.smulTower
    (AdjoinRoot.powerBasis' (yEquation_monic a x z)).basis
lemma u_degree [Nontrivial B] (x z : B) : (uEquation x z).natDegree=2 := by
  unfold uEquation
  compute_degree!
lemma y_degree [Nontrivial B] (a x z : B) : (yEquation a x z).natDegree=2 := by
  haveI : Nontrivial (URing x z) := Ideal.Quotient.nontrivial_iff.mpr (by
    intro h
    have he := (uEquation_monic x z).eq_one_of_isUnit (Ideal.span_singleton_eq_top.mp h)
    have hn := congrArg Polynomial.natDegree he
    rw [u_degree,natDegree_one] at hn
    omega)
  unfold yEquation
  compute_degree!
def fourBasis [Nontrivial B] (a x z : B) :
    Module.Basis (Fin 2×Fin 2) B (CoordinateRing a x z) :=
  (towerBasis a x z).reindex
    (Equiv.prodCongr (finCongr (u_degree x z)) (finCongr (y_degree a x z)))
instance coordinateRing_free (a x z : B) : Module.Free B (CoordinateRing a x z) :=
  Module.Free.of_basis (towerBasis a x z)
instance coordinateRing_finite (a x z : B) : Module.Finite B (CoordinateRing a x z) :=
  Module.Finite.of_basis (towerBasis a x z)
lemma coordinateRing_finrank [Nontrivial B] (a x z : B) :
    Module.finrank B (CoordinateRing a x z)=4 := by
  rw [Module.finrank_eq_card_basis (fourBasis a x z)]
  norm_num

variable {S : Type*} [CommRing S] [Algebra B S]
/-- The universal map is constructed from actual roots of the two equations. -/
def liftCoordinates (a x z : B) (U Y : S)
    (hU : U^2=algebraMap B S (x^4+z^4))
    (hY : Y^2=algebraMap B S (x*z)-algebraMap B S a*U) :
    CoordinateRing a x z →ₐ[B] S := by
  let φ : URing x z →ₐ[B] S := AdjoinRoot.liftAlgHom (uEquation x z)
    (Algebra.ofId B S) U (by simpa [uEquation] using sub_eq_zero.mpr hU)
  exact AdjoinRoot.liftAlgHom (yEquation a x z) φ Y
    (by simpa [yEquation,φ,AdjoinRoot.liftAlgHom,AdjoinRoot.lift_of,
      AdjoinRoot.lift_root] using sub_eq_zero.mpr hY)
lemma lift_y (a x z : B) (U Y : S) (hU) (hY) :
    liftCoordinates a x z U Y hU hY (y a x z)=Y := by
  simp [liftCoordinates,y,AdjoinRoot.liftAlgHom]
lemma lift_u (a x z : B) (U Y : S) (hU) (hY) :
    liftCoordinates a x z U Y hU hY (u a x z)=U := by
  simp [liftCoordinates,u,AdjoinRoot.liftAlgHom]
lemma coordinateHom_ext (a x z : B) {f g : CoordinateRing a x z →ₐ[B] S}
    (hU : f (u a x z)=g (u a x z)) (hY : f (y a x z)=g (y a x z)) : f=g := by
  apply AdjoinRoot.algHom_ext'
  · apply AdjoinRoot.algHom_ext
    exact hU
  · exact hY
/-- Monicity makes the base ring embed even when the base itself is nonreduced. -/
lemma monic_of_injective {S : Type*} [CommRing S] (f : S[X]) (hf : f.Monic)
    (hd : 0 < f.natDegree) : Function.Injective (AdjoinRoot.of f) := by
  intro a b hab
  apply sub_eq_zero.mp
  by_contra hn
  have hC : C (a-b) ≠ (0:S[X]) := by
    intro hc
    apply hn
    exact Polynomial.C_eq_zero.mp hc
  have hm := AdjoinRoot.mk_ne_zero_of_natDegree_lt hf hC (by simpa using hd)
  apply hm
  change AdjoinRoot.of f (a-b) = 0
  rw [map_sub, hab, sub_self]

lemma uRing_not_reduced [Nontrivial B] [CharP B 2] (x z : B) :
    ¬ IsReduced (URing x z) := by
  unfold URing uEquation
  rw [weighted_polynomial_char_two]
  exact monic_square_not_reduced _

/-- The nonzero nilpotent survives the second monic extension. -/
lemma coordinateRing_not_reduced [Nontrivial B] [CharP B 2] (a x z : B) :
    ¬ IsReduced (CoordinateRing a x z) := by
  intro hr
  letI := hr
  have hinj := monic_of_injective (yEquation a x z) (yEquation_monic a x z)
    (by rw [y_degree]; norm_num)
  have hu : IsReduced (URing x z) := isReduced_of_injective (AdjoinRoot.of (yEquation a x z)) hinj
  exact uRing_not_reduced x z hu

end ArithCoh.Parshin.OddCompensation.Tower
