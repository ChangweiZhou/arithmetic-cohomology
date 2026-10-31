import RequestProject.Deligne.ChartModel
import RequestProject.Deligne.LocSep

/-!
# A06 M10c: local duality on the model at `P`

* `jacP`: the Jacobian condition (M7 `jacobian_loc` from `LocCyc`);
* **`sepP`**: generic étaleness, `v f'(θ) = s ≠ 0` (M10a with `K = k(X)`);
* `psiP`, `psiP_dx` (`ψ(dx) = f'(θ)`), `psiP_rel` (`f'(θ) ω = ψ(ω) dx`);
* `PsiP`: `Ω_{A_P/k} ≃ₗ[k[X]_P] Hom_{k[X]_P}(A_P, k[X]_P)` (M6, now `k[X]_P`-linear), with
  `PsiP_trace`: `Tr(c ψ(ω)) = PsiP(ω)(f'(θ) c)`.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK
variable {k : Type u} [Field k] [IsAlgClosed k]
  {A : Type u} [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  [Module.Finite k[X] A] [Module.Free k[X] A] (P : Ideal k[X]) [P.IsMaximal] (hA : LocCyc k A)

local notation "TP" => Localization.AtPrime P
local notation "MP" => AdjoinRoot (fP P hA)

/-- The Jacobian condition on the local model (M7, from `LocCyc`). -/
theorem jacP : ∃ α β : MP, α * AdjoinRoot.mk (fP P hA) (derivative (fP P hA)) +
    β * AdjoinRoot.mk (fP P hA) (mc (locDer k P.primeCompl) (fP P hA)) = 1 :=
  jacobian_loc k P.primeCompl (fun Q hQ => (locCyc_model P hA).cyc Q hQ)

/-- **Generic étaleness of the local model**: `f'(θ) v = s` with `0 ≠ s ∈ k[X]_P`. -/
theorem sepP [CharZero k] : ∃ s ∈ nonZeroDivisors TP, ∃ v : MP,
    v * AdjoinRoot.mk (fP P hA) (derivative (fP P hA)) = algebraMap TP MP s := by
  letI : Algebra TP (FractionRing k[X]) := IsLocalization.instAlgebraLocalizationAtPrime P
  haveI : CharZero (FractionRing k[X]) :=
    charZero_of_injective_algebraMap (algebraMap k (FractionRing k[X])).injective
  haveI : IsScalarTower k TP (FractionRing k[X]) := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] TP, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  exact exists_mul_derivative_eq (K := FractionRing k[X]) (locDer k P.primeCompl)
    (locDer k (nonZeroDivisors k[X])) (locDer_compat k P.primeCompl (nonZeroDivisors k[X]))
    (jacP P hA).choose_spec.choose_spec

/-- The local `ψ = f'(θ) · ω/dx`. -/
abbrev psiP : Ω[MP⁄k] →ₗ[MP] MP := psi (locDer k P.primeCompl) (fP P hA)

lemma psiP_dx : psiP P hA (KaehlerDifferential.D k MP (algebraMap k[X] MP X)) =
    AdjoinRoot.mk (fP P hA) (derivative (fP P hA)) := by
  rw [IsScalarTower.algebraMap_apply k[X] TP MP]
  exact psi_x _ _ (locDer_X k P.primeCompl)

/-- `f'(θ) ω = ψ(ω) dx` in `Ω_{A_P/k}`. -/
lemma psiP_rel (ω : Ω[MP⁄k]) : AdjoinRoot.mk (fP P hA) (derivative (fP P hA)) • ω =
    psiP P hA ω • KaehlerDifferential.D k MP (algebraMap k[X] MP X) := by
  apply (psiE (locDer k P.primeCompl) (fP P hA) (locDer_X k P.primeCompl) (locD_eq k P.primeCompl)
    (jacP P hA).choose_spec.choose_spec).injective
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, psiE_apply, psiE_apply, psiP_dx]
  exact mul_comm _ _

variable [Nontrivial A]


lemma natDegree_fP' : (fP P hA).natDegree = (Module.finrank k[X] A - 1) + 1 := by
  rw [natDegree_fP, Nat.sub_add_cancel Module.finrank_pos]

/-- **The local duality `Ω_{A_P/k} ≅ Hom_{k[X]_P}(A_P, k[X]_P)`**, `k[X]_P`-linearly (M6/M7). -/
def PsiP : Ω[MP⁄k] ≃ₗ[TP] Module.Dual TP MP :=
  ((psiE (locDer k P.primeCompl) (fP P hA) (locDer_X k P.primeCompl) (locD_eq k P.primeCompl)
    (jacP P hA).choose_spec.choose_spec).restrictScalars TP).trans
    (ellE (cp_monic _ _) (natDegree_fP' P hA))

lemma PsiP_trace (ω : Ω[MP⁄k]) (c : MP) :
    Algebra.trace TP MP (c * psiP P hA ω) =
      PsiP P hA ω (AdjoinRoot.mk (fP P hA) (derivative (fP P hA)) * c) :=
  trace_eq_kaehlerDual _ _ (locDer_X k P.primeCompl) (locD_eq k P.primeCompl) _ _ _ ω c

end ArithCoh.Deligne.A06.LC
