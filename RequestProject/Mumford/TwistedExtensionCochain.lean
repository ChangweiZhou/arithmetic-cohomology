module

public import RequestProject.Mumford.GeometricExtensionCocycle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! The original connecting cocycle constructs a genuine product-term middle complex. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace ArithCoh.Mumford.TwistedExtensionCochain

variable {R : Type} [CommRing R]
  {P Q : CochainComplex (ModuleCat.{0} R) ℤ} (τ : Cocycle Q P 1)

def middleObjects (_τ : Cocycle Q P 1) (n : ℤ) : ModuleCat R :=
  ModuleCat.of R (P.X n × Q.X n)

def middleDifferential (n : ℤ) : middleObjects τ n ⟶ middleObjects τ (n + 1) :=
  ModuleCat.ofHom
    { toFun := fun x => (P.d n (n + 1) x.1 + (τ : Cochain Q P 1).v n (n + 1) rfl x.2,
        Q.d n (n + 1) x.2)
      map_add' := by intro x y; ext <;> simp [add_add_add_comm]
      map_smul' := by intro r x; ext <;> simp [smul_add] }

theorem middleDifferential_square (n : ℤ) :
    middleDifferential τ n ≫ middleDifferential τ (n + 1) = 0 := by
  have ht := Cochain.congr_v (Cocycle.δ_eq_zero τ 2) n (n + 1 + 1) (by omega)
  rw [δ_v 1 2 rfl _ n (n + 1 + 1) (by omega) (n + 1) (n + 1) (by omega) rfl] at ht
  rw [Int.negOnePow_even 2 (by decide), one_smul, Cochain.zero_v] at ht
  have hP := P.d_comp_d n (n + 1) (n + 1 + 1)
  have hQ := Q.d_comp_d n (n + 1) (n + 1 + 1)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have ht' := congrArg (fun f : Q.X n ⟶ P.X (n + 1 + 1) => f x.2) ht
  have hP' := congrArg (fun f : P.X n ⟶ P.X (n + 1 + 1) => f x.1) hP
  have hQ' := congrArg (fun f : Q.X n ⟶ Q.X (n + 1 + 1) => f x.2) hQ
  change P.d (n + 1) (n + 1 + 1) (P.d n (n + 1) x.1) = 0 at hP'
  change Q.d (n + 1) (n + 1 + 1) (Q.d n (n + 1) x.2) = 0 at hQ'
  change P.d (n + 1) (n + 1 + 1) ((τ : Cochain Q P 1).v n (n + 1) rfl x.2) +
    (τ : Cochain Q P 1).v (n + 1) (n + 1 + 1) rfl (Q.d n (n + 1) x.2) = 0 at ht'
  change (_ + _, _) = (0, 0)
  ext
  · change P.d (n + 1) (n + 1 + 1)
        (P.d n (n + 1) x.1 + (τ : Cochain Q P 1).v n (n + 1) rfl x.2) +
        (τ : Cochain Q P 1).v (n + 1) (n + 1 + 1) rfl (Q.d n (n + 1) x.2) = 0
    rw [map_add, hP']
    simpa using ht'
  · exact hQ'

def middleComplex : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.of (middleObjects τ) (middleDifferential τ) (middleDifferential_square τ)

def leftInclusion : P ⟶ middleComplex τ where
  f n := ModuleCat.ofHom (LinearMap.inl R (P.X n) (Q.X n))
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [middleComplex, CochainComplex.of_d, middleDifferential,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    change (P.d i (i + 1) x + (τ : Cochain Q P 1).v i (i + 1) rfl 0,
      Q.d i (i + 1) 0) = (P.d i (i + 1) x, 0)
    simp

def rightProjection : middleComplex τ ⟶ Q where
  f n := ModuleCat.ofHom (LinearMap.snd R (P.X n) (Q.X n))
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    simp only [middleComplex, CochainComplex.of_d, middleDifferential,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    rfl

def middleSequence : ShortComplex (CochainComplex (ModuleCat R) ℤ) :=
  ShortComplex.mk (leftInclusion τ) (rightProjection τ) (by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    rfl)

theorem middleSequence_shortExact : (middleSequence τ).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
    intro x
    change x.2 = 0 ↔ ∃ y, (y, 0) = x
    constructor
    · intro h; exact ⟨x.1, by ext <;> simp [h]⟩
    · rintro ⟨y, rfl⟩; rfl
  · apply (ModuleCat.mono_iff_injective _).mpr
    intro x y h
    exact congrArg Prod.fst h
  · apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    exact ⟨(0, y), rfl⟩

end ArithCoh.Mumford.TwistedExtensionCochain
