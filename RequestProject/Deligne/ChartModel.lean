import RequestProject.Deligne.ChartLocalMonogenic
import RequestProject.Deligne.LocKaehlerDual

/-!
# A06 M10b: the local monogenic model of a chart ring at a maximal ideal of `k[X]`

`k` algebraically closed, `A` finite free over `k[X]` with `LocCyc k A`, `P` maximal:
* `exists_eq_X_sub_C`, `res_surj_max`: `P = (X − a)` and the residue field of `k[X]_P` is `k`;
* `BP A P = A_P`, free over `k[X]_P` of rank `rank_{k[X]} A` (`finrank_BP`);
* `genP`, `fP = charpoly θ`, `eP : k[X]_P[X]/(f) ≃ A_P` (M9 for an arbitrary maximal `P`);
* the model `AdjoinRoot (fP P hA)` as an `A`-algebra (`algA`), a localization of `A` at `P`
  (`isLoc_model`), with `natDegree_fP` and `locCyc_model`.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
open ArithCoh.Deligne.A06.MK
variable {k : Type u} [Field k]

/-- Over an algebraically closed field every maximal ideal of `k[X]` is `(X − a)`. -/
theorem exists_eq_X_sub_C [IsAlgClosed k] (P : Ideal k[X]) [hP : P.IsMaximal] :
    ∃ a : k, P = Ideal.span {X - C a} := by
  obtain ⟨g, rfl⟩ := (IsPrincipalIdealRing.principal P).principal
  by_cases hg : g.degree = 0
  · exfalso
    rw [eq_C_of_degree_eq_zero hg] at hP
    have hc : g.coeff 0 ≠ 0 := fun h0 => by
      rw [eq_C_of_degree_eq_zero hg, h0, C_0] at hg; simp at hg
    exact hP.ne_top (Ideal.span_singleton_eq_top.mpr (isUnit_C.mpr (Ne.isUnit hc)))
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root g hg
  refine ⟨a, hP.eq_of_le (isMaximal_X_sub_C a).ne_top ?_⟩
  rw [Submodule.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact dvd_iff_isRoot.mpr ha

/-- The residue field of `k[X]_P` is `k` for every maximal `P`. -/
lemma res_surj_max [IsAlgClosed k] (P : Ideal k[X]) [P.IsMaximal] :
    Function.Surjective (algebraMap k (IsLocalRing.ResidueField (Localization.AtPrime P))) := by
  obtain ⟨a, rfl⟩ := exists_eq_X_sub_C P
  exact res_surj_X_sub_C a

variable (A : Type u) [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A]
  (P : Ideal k[X]) [P.IsMaximal]

/-- `A_P`, the chart ring localized over `k[X]_P`. -/
abbrev BP : Type u := Localization (Algebra.algebraMapSubmonoid A P.primeCompl)

instance : IsScalarTower k (Localization.AtPrime P) (BP A P) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (Localization.AtPrime P), ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k A (BP A P), IsScalarTower.algebraMap_apply k[X] A (BP A P),
      IsScalarTower.algebraMap_apply k k[X] A]

variable [Module.Finite k[X] A] [Module.Free k[X] A]

/-- The basis of `A_P` over `k[X]_P` induced from `A`. -/
def bP : Module.Basis (Module.Free.ChooseBasisIndex k[X] A) (Localization.AtPrime P) (BP A P) :=
  (Module.Free.chooseBasis k[X] A).localizationLocalization (Localization.AtPrime P) P.primeCompl (BP A P)

instance : Module.Free (Localization.AtPrime P) (BP A P) := Module.Free.of_basis (bP A P)
instance : Module.Finite (Localization.AtPrime P) (BP A P) := Module.Finite.of_basis (bP A P)

omit [Algebra k A] [IsScalarTower k k[X] A] in
lemma finrank_BP : Module.finrank (Localization.AtPrime P) (BP A P) = Module.finrank k[X] A := by
  rw [Module.finrank_eq_card_basis (bP A P), Module.finrank_eq_card_chooseBasisIndex]

variable [IsAlgClosed k] {A} (hA : LocCyc k A)

/-- A generator of `A_P` over `k[X]_P`. -/
def genP : BP A P :=
  (exists_gen_loc (res_surj_max P) (hA.of_isLocalization (B := BP A P)
    (Algebra.algebraMapSubmonoid A P.primeCompl))).choose

lemma genP_spec : Algebra.adjoin (Localization.AtPrime P) {genP P hA} = ⊤ :=
  (exists_gen_loc (res_surj_max P) (hA.of_isLocalization (B := BP A P)
    (Algebra.algebraMapSubmonoid A P.primeCompl))).choose_spec

/-- The monic equation of the generator: `charpoly θ`. -/
abbrev fP : (Localization.AtPrime P)[X] := cp (Localization.AtPrime P) (genP P hA)

/-- The local monogenic model `k[X]_P[X]/(f) ≅ A_P`. -/
def eP : AdjoinRoot (fP P hA) ≃ₐ[Localization.AtPrime P] BP A P :=
  monoEquiv (Localization.AtPrime P) (genP P hA) (genP_spec P hA)

/-- `A → A_P ≅ k[X]_P[X]/(f)`. -/
instance algA : Algebra A (AdjoinRoot (fP P hA)) :=
  (((eP P hA).symm : BP A P →ₐ[Localization.AtPrime P] _).toRingHom.comp (algebraMap A (BP A P))).toAlgebra

lemma algebraMap_A (a : A) : algebraMap A (AdjoinRoot (fP P hA)) a = (eP P hA).symm (algebraMap A (BP A P) a) := rfl

instance : IsScalarTower k[X] A (AdjoinRoot (fP P hA)) :=
  IsScalarTower.of_algebraMap_eq fun p => by
    rw [algebraMap_A, ← IsScalarTower.algebraMap_apply k[X] A (BP A P),
      IsScalarTower.algebraMap_apply k[X] (Localization.AtPrime P) (BP A P), AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]

instance : IsScalarTower k A (AdjoinRoot (fP P hA)) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] A, ← IsScalarTower.algebraMap_apply k[X] A,
      ← IsScalarTower.algebraMap_apply]

instance isLoc_model : IsLocalization (Algebra.algebraMapSubmonoid A P.primeCompl) (AdjoinRoot (fP P hA)) :=
  IsLocalization.isLocalization_of_algEquiv _
    (AlgEquiv.ofRingEquiv (f := (eP P hA).symm.toRingEquiv) fun _ => rfl)

theorem natDegree_fP [Nontrivial A] : (fP P hA).natDegree = Module.finrank k[X] A := by
  rw [fP, cp, LinearMap.charpoly_natDegree, finrank_BP]

theorem locCyc_model : LocCyc k (AdjoinRoot (fP P hA)) :=
  hA.of_isLocalization (Algebra.algebraMapSubmonoid A P.primeCompl)

end ArithCoh.Deligne.A06.LC
