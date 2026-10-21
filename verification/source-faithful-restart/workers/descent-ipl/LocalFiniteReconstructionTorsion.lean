/- Exact selected upstream proofs on existing Source/Actual carriers.
See LocalFiniteReconstructionProvenance.json for source hashes and ranges. -/
import ActualPAdicGaloisFrobenioid
import LocalFiniteReconstructionModelTypes

namespace Iut.Frobenioid
open CategoryTheory
namespace GaloisModel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type} [AddCommGroup M] [DistribMulAction G M]
variable {ℓ : M →+ ℝ} {hℓ : ∀ (g : G) (m : M), ℓ (g • m) = ℓ m} {Γ : AddSubgroup ℝ}
theorem hasAllTorsion
    (hT : ∀ n : ℕ, 2 ≤ n → ∃ m : M, m ≠ 0 ∧ n • m = 0 ∧ ℓ m = 0 ∧
      IsOpen (MulAction.stabilizer G m : Set G)) :
    HasAllTorsion (bGal G ℓ hℓ Γ) := by
  intro A n hn
  obtain ⟨m, hm0, hmn, hℓm, hopen⟩ := hT n hn
  let C : OrbitObj G := ⟨A.H ⊓ MulAction.stabilizer G m, A.isOpen.inter hopen⟩
  have hle : C.H ≤ MulAction.stabilizer G (QuotientGroup.mk 1 : G ⧸ A.H) := fun h hh => by
    rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact mk_eq_one_iff.mpr hh.1
  refine ⟨C, pointHom C A _ hle, ⟨m, ?_, fun h hh => hh.2⟩, fun h => hm0 ?_,
    Subtype.ext ?_⟩
  · change ℓ m ∈ Γ
    rw [hℓm]; exact Γ.zero_mem
  · exact congrArg Subtype.val h
  · change n • m = 0
    exact hmn


end GaloisModel
namespace PAdicGalois
variable (p : ℕ) [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
instance : Algebra.IsIntegral K (PadicAlgCl p) :=
  Algebra.IsIntegral.tower_top (R := ℚ_[p])

/-- **Roots of unity**: for every `n ≥ 2`, `K̄^×` has a nontrivial `n`-torsion element of norm `1`
with open stabilizer in `G_K`. -/
theorem torsion (n : ℕ) (hn : 2 ≤ n) :
    ∃ m : Mul p, m ≠ 0 ∧ n • m = 0 ∧ ord p m = 0 ∧
      IsOpen (MulAction.stabilizer (GK p K) m : Set (GK p K)) := by
  haveI : NeZero (n : ℚ_[p]) := ⟨by exact_mod_cast (show n ≠ 0 by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let u : (PadicAlgCl p)ˣ := Units.mk0 ζ hζ0
  refine ⟨Additive.ofMul u, fun h => ?_, ?_, ?_, ?_⟩
  · have h1 : ζ = 1 := by
      have := congrArg (fun x : Mul p => ((Additive.toMul x : (PadicAlgCl p)ˣ) : PadicAlgCl p)) h
      simpa [u] using this
    exact (hζ.pow_ne_one_of_pos_of_lt (l := 1) one_ne_zero (by omega)) (by rw [pow_one]; exact h1)
  · change Additive.ofMul (u ^ n) = Additive.ofMul 1
    congr 1
    exact Units.ext (by simp [u, hζ.pow_eq_one])
  · change -Real.logb p ‖ζ‖ = 0
    have h1 : ‖ζ‖ ^ n = 1 := by rw [← norm_pow, hζ.pow_eq_one, norm_one]
    have h2 : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp h1
    rw [h2, Real.logb_one, neg_zero]
  · have hst : (MulAction.stabilizer (GK p K) (Additive.ofMul u) : Set (GK p K)) =
        MulAction.stabilizer (GK p K) ζ := by
      ext σ
      simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
      constructor
      · intro h
        have := congrArg (fun x : Mul p => ((Additive.toMul x : (PadicAlgCl p)ˣ) : PadicAlgCl p)) h
        simpa [smul_toMul, u] using this
      · intro h
        apply congrArg Additive.ofMul
        exact Units.ext (by simpa [u] using h)
    rw [hst]
    exact stabilizer_isOpen_of_isIntegral ζ

instance : IsGalois K (PadicAlgCl p) := by
  haveI : IsAlgClosure K (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  haveI : Normal K (PadicAlgCl p) := IsAlgClosure.normal K (PadicAlgCl p)
  exact IsGalois.mk


end PAdicGalois
end Iut.Frobenioid
#print axioms Iut.Frobenioid.GaloisModel.hasAllTorsion
#print axioms Iut.Frobenioid.PAdicGalois.torsion
