import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
The quadratic cover associated to y² = f g on a scheme covered by D(f), D(g).
It is presented by s² = f, t² = g, st = y. Unlike the single Kummer equation
s² = f, this presentation extends over f = 0 when g is invertible.

The arithmetic instance is the actual affine coordinate ring of a Weierstrass
curve; see `ActualWeierstrassCover`. These are coordinate rings and algebra
maps, rather than numerical substitutes for a covering.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Polynomial

namespace Iut.SourceFaithful.UnramifiedQuadraticCover

universe u
variable {R : Type u} [CommRing R] (f g y : R)

def relations : Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 0 ^ 2 - MvPolynomial.C f,
    MvPolynomial.X 1 ^ 2 - MvPolynomial.C g,
    MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C y}

abbrev Cover := MvPolynomial (Fin 2) R ⧸ relations f g y

def s : Cover f g y := Ideal.Quotient.mk _ (MvPolynomial.X 0)
def t : Cover f g y := Ideal.Quotient.mk _ (MvPolynomial.X 1)

lemma s_sq : s f g y ^ 2 = algebraMap R (Cover f g y) f := by
  have h : MvPolynomial.X 0 ^ 2 - MvPolynomial.C f ∈ relations f g y :=
    Ideal.subset_span (by simp)
  have := Ideal.Quotient.eq_zero_iff_mem.2 h
  simpa only [map_sub, map_pow, sub_eq_zero, s, ← MvPolynomial.algebraMap_eq,
    Ideal.Quotient.mk_algebraMap] using this

lemma t_sq : t f g y ^ 2 = algebraMap R (Cover f g y) g := by
  have h : MvPolynomial.X 1 ^ 2 - MvPolynomial.C g ∈ relations f g y :=
    Ideal.subset_span (by simp)
  have := Ideal.Quotient.eq_zero_iff_mem.2 h
  simpa only [map_sub, map_pow, sub_eq_zero, t, ← MvPolynomial.algebraMap_eq,
    Ideal.Quotient.mk_algebraMap] using this

lemma s_mul_t : s f g y * t f g y = algebraMap R (Cover f g y) y := by
  have h : MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C y ∈ relations f g y :=
    Ideal.subset_span (by simp)
  have := Ideal.Quotient.eq_zero_iff_mem.2 h
  simpa only [map_sub, map_mul, sub_eq_zero, s, t, ← MvPolynomial.algebraMap_eq,
    Ideal.Quotient.mk_algebraMap] using this

lemma hom_ext {A : Type*} [CommRing A] [Algebra R A]
    {φ ψ : Cover f g y →ₐ[R] A}
    (hs : φ (s f g y) = ψ (s f g y)) (ht : φ (t f g y) = ψ (t f g y)) : φ = ψ := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
  fin_cases i
  exacts [hs, ht]

def lift {A : Type*} [CommRing A] [Algebra R A] (a b : A)
    (ha : a ^ 2 = algebraMap R A f) (hb : b ^ 2 = algebraMap R A g)
    (hab : a * b = algebraMap R A y) : Cover f g y →ₐ[R] A :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![a, b]) (fun p hp => by
    have hle : relations f g y ≤ RingHom.ker
        (MvPolynomial.aeval (R := R) ![a, b]).toRingHom := by
      rw [relations, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp [RingHom.mem_ker, ha, hb, hab]
    exact hle hp)

@[simp] lemma lift_s {A : Type*} [CommRing A] [Algebra R A] (a b : A)
    (ha : a ^ 2 = algebraMap R A f) (hb : b ^ 2 = algebraMap R A g)
    (hab : a * b = algebraMap R A y) : lift f g y a b ha hb hab (s f g y) = a := by
  simp [lift, s]

@[simp] lemma lift_t {A : Type*} [CommRing A] [Algebra R A] (a b : A)
    (ha : a ^ 2 = algebraMap R A f) (hb : b ^ 2 = algebraMap R A g)
    (hab : a * b = algebraMap R A y) : lift f g y a b ha hb hab (t f g y) = b := by
  simp [lift, t]

lemma integral_s : IsIntegral R (s f g y) := by
  refine ⟨X ^ 2 - C f, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  simp [s_sq]

lemma integral_t : IsIntegral R (t f g y) := by
  refine ⟨X ^ 2 - C g, monic_X_pow_sub_C _ two_ne_zero, ?_⟩
  simp [t_sq]

lemma adjoin_generators : Algebra.adjoin R ({s f g y, t f g y} : Set (Cover f g y)) = ⊤ := by
  apply top_unique
  intro a ha
  clear ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq => simpa only [map_add] using add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply mul_mem hp
    fin_cases i <;> exact Algebra.subset_adjoin (by simp [s, t])

instance finite : Module.Finite R (Cover f g y) := by
  haveI : Module.Finite R (Algebra.adjoin R ({s f g y, t f g y} : Set (Cover f g y))) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _) (by
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      exacts [integral_s f g y, integral_t f g y])
  exact Module.Finite.of_surjective (Algebra.adjoin R
    ({s f g y, t f g y} : Set (Cover f g y))).val.toLinearMap (by
      intro a
      exact ⟨⟨a, by rw [adjoin_generators]; trivial⟩, rfl⟩)

def swap : Cover f g y ≃ₐ[R] Cover g f y :=
  AlgEquiv.ofAlgHom
    (lift f g y (t g f y) (s g f y) (t_sq g f y) (s_sq g f y)
      (by rw [mul_comm, s_mul_t]))
    (lift g f y (t f g y) (s f g y) (t_sq f g y) (s_sq f g y)
      (by rw [mul_comm, s_mul_t]))
    (hom_ext g f y (by simp) (by simp))
    (hom_ext f g y (by simp) (by simp))

@[simp] lemma swap_s : swap f g y (s f g y) = t g f y := by simp [swap]
@[simp] lemma swap_t : swap f g y (t f g y) = s g f y := by simp [swap]

def involution : Cover f g y ≃ₐ[R] Cover f g y :=
  let h := lift f g y (-(s f g y)) (-(t f g y))
    ((neg_sq (s f g y)).trans (s_sq f g y))
    ((neg_sq (t f g y)).trans (t_sq f g y))
    ((neg_mul_neg (s f g y) (t f g y)).trans (s_mul_t f g y))
  AlgEquiv.ofAlgHom h h (hom_ext f g y (by simp [h]) (by simp [h]))
    (hom_ext f g y (by simp [h]) (by simp [h]))

@[simp] lemma involution_s : involution f g y (s f g y) = -(s f g y) := by simp [involution]
@[simp] lemma involution_t : involution f g y (t f g y) = -(t f g y) := by simp [involution]

lemma involution_involution (a : Cover f g y) :
    involution f g y (involution f g y a) = a := by
  have h : (involution f g y).toAlgHom.comp (involution f g y).toAlgHom =
      AlgHom.id R _ := hom_ext f g y (by simp) (by simp)
  exact AlgHom.congr_fun h a

end Iut.SourceFaithful.UnramifiedQuadraticCover
