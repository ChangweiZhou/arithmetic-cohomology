import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-! A genuine square-zero first-jet witness for the nonprincipal diagonal
ideal in the algebraic node self-product. The completed local Cartier
statement requires the additional localization/completion comparison. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtySix
variable {k : Type*} [Field k]

abbrev FirstJet (k : Type*) [Field k] := TrivSqZeroExt k (k × k)

theorem firstJet_pair_not_principal {A : Type*} [CommRing A]
    (φ : A →+* FirstJet k) (g h : A)
    (hg : φ g = TrivSqZeroExt.inr (1, 0))
    (hh : φ h = TrivSqZeroExt.inr (0, 1)) :
    ¬ (Ideal.span ({g, h} : Set A)).IsPrincipal := by
  intro hp
  let I := Ideal.span ({g, h} : Set A)
  obtain ⟨r, hr⟩ := hp.principal
  let ψ := (TrivSqZeroExt.fstHom k k (k × k)).toRingHom.comp φ
  have hI : I ≤ RingHom.ker ψ := by
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · simp [ψ, hg]
    · have : z = h := Set.mem_singleton_iff.mp hz
      subst z
      simp [ψ, hh]
  have hrI : r ∈ I := by
    dsimp only [I]
    rw [hr]
    exact Ideal.mem_span_singleton_self r
  have hr0 : (φ r).fst = 0 := hI hrI
  have hgI : g ∈ I := Ideal.subset_span (by simp)
  have hhI : h ∈ I := Ideal.subset_span (by simp)
  dsimp only [I] at hgI hhI
  rw [hr] at hgI hhI
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hgI
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hhI
  have ha' := congrArg (fun z : FirstJet k => z.snd) (congrArg φ ha)
  have hb' := congrArg (fun z : FirstJet k => z.snd) (congrArg φ hb)
  simp only [map_mul, hg, hh, TrivSqZeroExt.snd_mul, hr0,
    TrivSqZeroExt.snd_inr, MulOpposite.op_zero, zero_smul, add_zero] at ha' hb'
  have ha1 := congrArg Prod.fst ha'
  have ha2 := congrArg Prod.snd ha'
  have hb1 := congrArg Prod.fst hb'
  have hb2 := congrArg Prod.snd hb'
  change (φ a).fst * (φ r).snd.1 = 1 at ha1
  change (φ a).fst * (φ r).snd.2 = 0 at ha2
  change (φ b).fst * (φ r).snd.1 = 0 at hb1
  change (φ b).fst * (φ r).snd.2 = 1 at hb2
  apply one_ne_zero (α := k)
  calc
    1 = ((φ a).fst * (φ r).snd.1) * ((φ b).fst * (φ r).snd.2) := by rw [ha1, hb2, mul_one]
    _ = ((φ a).fst * (φ r).snd.2) * ((φ b).fst * (φ r).snd.1) := by ring
    _ = 0 := by rw [ha2, zero_mul]

def nodeEquation : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3

abbrev NodeRing (k : Type*) [Field k] :=
  MvPolynomial (Fin 4) k ⧸ Ideal.span ({nodeEquation} : Set (MvPolynomial (Fin 4) k))

def polynomialFirstJet : MvPolynomial (Fin 4) k →+* FirstJet k :=
  MvPolynomial.eval₂Hom (algebraMap k (FirstJet k))
    ![TrivSqZeroExt.inr (1, 0), TrivSqZeroExt.inr (0, 1), 0, 0]

theorem polynomialFirstJet_node : polynomialFirstJet (nodeEquation : MvPolynomial (Fin 4) k) = 0 := by
  simp [polynomialFirstJet, nodeEquation,
    TrivSqZeroExt.inr_mul_inr]

def nodeFirstJet : NodeRing k →+* FirstJet k :=
  Ideal.Quotient.lift _ polynomialFirstJet (by
    change Ideal.span ({nodeEquation} : Set (MvPolynomial (Fin 4) k)) ≤
      RingHom.ker (polynomialFirstJet (k := k))
    apply Ideal.span_le.mpr
    intro z hz
    have hz' : z = nodeEquation := Set.mem_singleton_iff.mp hz
    subst z
    exact polynomialFirstJet_node)

def nodeCoordinate (i : Fin 4) : NodeRing k := Ideal.Quotient.mk _ (MvPolynomial.X i)
def diagonalIdeal : Ideal (NodeRing k) :=
  Ideal.span ({nodeCoordinate 0 - nodeCoordinate 2,
    nodeCoordinate 1 - nodeCoordinate 3} : Set (NodeRing k))

theorem diagonalIdeal_not_principal : ¬ (diagonalIdeal : Ideal (NodeRing k)).IsPrincipal := by
  apply firstJet_pair_not_principal nodeFirstJet
  · simp [nodeFirstJet, nodeCoordinate, polynomialFirstJet, MvPolynomial.eval₂Hom_X']
  · simp [nodeFirstJet, nodeCoordinate, polynomialFirstJet, MvPolynomial.eval₂Hom_X']

end ArithCoh.Parshin.IterationThirtySix
