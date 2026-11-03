import RequestProject.Parshin.PicardCompletedCharacters.Products
import RequestProject.Parshin.PicardInvariantNormalization2.CoordinateRegularity
import RequestProject.Parshin.PicardInvariantNormalization.CompletedCover
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedCharacters
open PicardToricIntegration PicardInvariantNormalization FermatTameNormalization
variable {R : Type*} [CommRing R]
local instance CoverInjectionSelfAction (s : R) : MulAction (SeriesNode s) (SeriesNode s) :=
  Monoid.toMulAction _
local instance CoverInjectionSelfModule (s : R) : Module (SeriesNode s) (SeriesNode s) :=
  Semiring.toModule

/-- Actual source-cover injection using concrete character projectors and
coordinate regularity. No target domain, normality or abstract grading input. -/
theorem completed_cover_injective (s : R) (hs : IsLeftRegular s)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    Function.Injective (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg) := by
  rcases subsingleton_or_nontrivial (SeriesNode (s^3)) with ht | ht
  · letI := ht
    have hz : (0 : CompletedCover s c) = 1 := by
      simpa using congrArg (algebraMap (SeriesNode (s^3)) (CompletedCover s c))
        (Subsingleton.elim (0 : SeriesNode (s^3)) 1)
    letI : Subsingleton (CompletedCover s c) := subsingleton_of_zero_eq_one hz
    exact fun _ _ _ => Subsingleton.elim _ _
  · letI := ht
    let g := gamma.map (completedBaseMap s).toMonoidHom
    let f := completedCoverMap s c g hg
    let y : SeriesNode s := (g : SeriesNode s) * seriesU s ^ 2
    let basis := kummerBasis (SeriesNode (s^3)) 3 (seriesU (s^3)^2*c) (by decide)
    let k : Fin 3 → ZMod 3 := fun i => (2*i.val : ℕ)
    have hk : Function.Injective k := by decide
    have hyr : IsLeftRegular y := g.isRegular.left.mul
      ((PicardInvariantNormalization2.seriesU_regular s hs).pow 2)
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    let v : Fin 3 → SeriesNode s := fun i => completedBaseMap s (basis.repr x i) * y^i.val
    have hv : ∀ i j, projection s j (v i) = if k i = j then v i else 0 := by
      intro i j
      have he : v i = completedBaseMap s (basis.repr x i * (gamma : SeriesNode (s^3))^i.val) *
          seriesU s ^ (2*i.val) := by
        change completedBaseMap s (basis.repr x i) *
          (completedBaseMap s (gamma : SeriesNode (s^3)) * seriesU s ^ 2)^i.val = _
        rw [map_mul,map_pow,mul_pow,pow_mul]
        ring
      rw [he,projection_base_pow]
    have hfb : ∀ b, f (algebraMap (SeriesNode (s^3))
        (KummerAlgebra (SeriesNode (s^3)) 3 (seriesU (s^3)^2*c)) b) =
        completedBaseMap s b := completedCoverMap_base s c g hg
    have hfr : f (kummerRoot (SeriesNode (s^3)) 3 (seriesU (s^3)^2*c)) = y :=
      completedCoverMap_root s c g hg
    have hsum : ∑ i, v i = 0 := by
      have hh := congrArg f (basis.sum_repr x)
      simp only [map_sum,Algebra.smul_def,map_mul,hfb,
        basis,kummerBasis_apply,map_pow,hfr] at hh
      change ∑ i, v i = f x at hh
      exact hh.trans hx
    have hz : ∀ i, v i = 0 := by
      intro i
      have hh := congrArg (projection s (k i)) hsum
      rw [map_sum,map_zero,Finset.sum_eq_single i] at hh
      · simpa only [hv,ite_true] using hh
      · intro j _ hji
        rw [hv,if_neg (fun he => hji (hk he))]
      · simp
    apply basis.repr.injective
    ext i
    have hc : completedBaseMap s (basis.repr x i) = 0 := by
      apply hyr.pow i.val
      change y^i.val * completedBaseMap s (basis.repr x i) = y^i.val * 0
      rw [mul_zero,mul_comm]
      exact hz i
    have hb := PicardInvariantNormalization2.completedBaseMap_injective s (hc.trans (map_zero _).symm)
    rw [map_zero]
    exact hb

/-- For a domain coefficient ring, nonzero s supplies all cancellation data. -/
theorem domain_completed_cover_injective [IsDomain R] (s : R) (hs : s ≠ 0)
    (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    Function.Injective (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg) :=
  completed_cover_injective s (fun _ _ h => mul_left_cancel₀ hs h) c gamma hg
end ArithCoh.Parshin.PicardCompletedCharacters
