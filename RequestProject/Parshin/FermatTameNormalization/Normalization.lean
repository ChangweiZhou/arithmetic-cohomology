module

public import RequestProject.Parshin.FermatTameNormalization.IntegralClosure
public import RequestProject.Parshin.FermatTameNormalization.Projectors

/-! The integral closure of the actual full Kummer fibre is proved to be
exactly the normalizing lattice, using actual integral cyclic projectors and
the derived DVR eigenterm criterion. No irreducibility, closure characterization,
integral-basis status, or index formula is assumed. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]

abbrev TameKummerAlgebra (n m : ℕ) (a pi : R) :=
  KummerAlgebra F n (algebraMap R F (a*pi^m))

/-- The actual quotient root, regarded in its integral closure. -/
def tameIntegralRoot (n m : ℕ) (hn : 0 < n) (a pi : R) :
    integralClosure R (TameKummerAlgebra (F := F) n m a pi) :=
  ⟨kummerRoot F n (algebraMap R F (a*pi^m)), by
    apply IsIntegral.of_pow hn
    rw [kummerRoot_pow, ← IsScalarTower.algebraMap_apply R F]
    exact isIntegral_algebraMap⟩

@[simp] theorem tameIntegralRoot_coe (n m : ℕ) (hn : 0 < n) (a pi : R) :
    (tameIntegralRoot (F := F) n m hn a pi : TameKummerAlgebra (F := F) n m a pi) =
      kummerRoot F n (algebraMap R F (a*pi^m)) := rfl

theorem tameRoot_power (n m : ℕ) (a pi : R) :
    kummerRoot F n (algebraMap R F (a*pi^m))^n =
      algebraMap F (TameKummerAlgebra (F := F) n m a pi)
        ((algebraMap R F a)*(algebraMap R F pi)^m) := by
  simpa only [map_mul, map_pow] using
    kummerRoot_pow F n (algebraMap R F (a*pi^m))

theorem tame_components_integral (n m : ℕ) (hn : 0 < n) (a pi ζ invn : R)
    (hζ : IsPrimitiveRoot ζ n) (hinv : invn*(n:R)=1)
    (z : TameKummerAlgebra (F := F) n m a pi) (hz : IsIntegral R z)
    (i : Fin n) :
    IsIntegral R (algebraMap F (TameKummerAlgebra (F := F) n m a pi)
      ((kummerBasis F n (algebraMap R F (a*pi^m)) hn).repr z i) *
        kummerRoot F n (algebraMap R F (a*pi^m))^i.val) := by
  simpa only [kummerBasis_apply, Algebra.smul_def] using
    integral_coordinate_term n (algebraMap R F (a*pi^m)) hn ζ invn hζ hinv i hz

/-- Maximality for the actual tame full fibre, including split fibres. -/
theorem tameIntegralClosure_eq (n m : ℕ) (hn : 0 < n) (a pi : R)
    (ha : IsUnit a) (hpi : Irreducible pi) (ζ invn : R)
    (hζ : IsPrimitiveRoot ζ n) (hinv : invn*(n:R)=1) :
    (integralClosure R (TameKummerAlgebra (F := F) n m a pi)).toSubmodule =
      normalizingSpan (R := R) (kummerBasis F n (algebraMap R F (a*pi^m)) hn)
        (algebraMap R F pi) (uniformizer_image_ne_zero (F := F) pi hpi)
        (fun i : Fin n => i.val*m/n) := by
  letI := kummer_nontrivial F n (algebraMap R F (a*pi^m)) hn
  exact integralClosure_eq_normalizingSpan_of_components hn a pi ha hpi
    (kummerRoot F n (algebraMap R F (a*pi^m))) (tameRoot_power n m a pi)
    (kummerBasis F n (algebraMap R F (a*pi^m)) hn)
    (kummerBasis_apply F n (algebraMap R F (a*pi^m)) hn)
    (tame_components_integral n m hn a pi ζ invn hζ hinv)

/-- The actual R-basis of the integral closure is constructed after maximality. -/
def tameNormalizationBasis (n m : ℕ) (hn : 0 < n) (a pi : R)
    (ha : IsUnit a) (hpi : Irreducible pi) (ζ invn : R)
    (hζ : IsPrimitiveRoot ζ n) (hinv : invn*(n:R)=1) :
    Module.Basis (Fin n) R (integralClosure R (TameKummerAlgebra (F := F) n m a pi)) := by
  letI := kummer_nontrivial F n (algebraMap R F (a*pi^m)) hn
  exact integralClosureBasis_of_components hn a pi ha hpi
    (kummerRoot F n (algebraMap R F (a*pi^m))) (tameRoot_power n m a pi)
    (kummerBasis F n (algebraMap R F (a*pi^m)) hn)
    (kummerBasis_apply F n (algebraMap R F (a*pi^m)) hn)
    (tame_components_integral n m hn a pi ζ invn hζ hinv)

@[simp] theorem tameNormalizationBasis_apply (n m : ℕ) (hn : 0 < n) (a pi : R)
    (ha : IsUnit a) (hpi : Irreducible pi) (ζ invn : R)
    (hζ : IsPrimitiveRoot ζ n) (hinv : invn*(n:R)=1) (i : Fin n) :
    ((tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv) i :
      TameKummerAlgebra (F := F) n m a pi) =
        ((algebraMap R F pi)^(i.val*m/n))⁻¹ •
          kummerRoot F n (algebraMap R F (a*pi^m))^i.val := by
  letI := kummer_nontrivial F n (algebraMap R F (a*pi^m)) hn
  exact integralClosureBasis_of_components_apply hn a pi ha hpi
    (kummerRoot F n (algebraMap R F (a*pi^m))) (tameRoot_power n m a pi)
    (kummerBasis F n (algebraMap R F (a*pi^m)) hn)
    (kummerBasis_apply F n (algebraMap R F (a*pi^m)) hn)
    (tame_components_integral n m hn a pi ζ invn hζ hinv) i

end ArithCoh.Parshin.FermatTameNormalization
