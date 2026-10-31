import RequestProject.Deligne.MonogenicNakayama
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Module

/-!
# A06 M9: local monogenicity of a chart ring over `k[x]_{(x−a)}` (handoff item 2)

For `A` finite free over `k[X]` (a chart ring over `ℂ[x]`) with `Ω_{A/k}` locally cyclic and `k`
algebraically closed, at every point `a`:
* `Tloc a = k[X]_{(X−a)}`, `Bloc A a = A_{(X−a)}`, with `Bloc` finite free over `Tloc`;
* **`exists_gen_bloc`**: `Bloc A a = Tloc a [θ]`;
* **`blocEquiv`**: `Tloc a [X]/(charpoly θ) ≃ₐ[Tloc a] Bloc A a`;
* `locCyc_adjoinRoot`: `LocCyc k (Tloc a [X]/(charpoly θ))`, hence M7's `hcyc` (`LocCyc.cyc`).
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.LC
variable {k : Type u} [Field k]

/-- Transfer of `LocCyc` along a `k`-algebra isomorphism. -/
theorem LocCyc.of_algEquiv {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (e : B ≃ₐ[k] C) (h : LocCyc k B) : LocCyc k C := by
  letI : Algebra B C := e.toRingHom.toAlgebra
  haveI : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  exact h.of_surjective e.surjective

/-- `(X − a)` is maximal. -/
lemma isMaximal_X_sub_C (a : k) : (Ideal.span {X - C a} : Ideal k[X]).IsMaximal :=
  Ideal.Quotient.maximal_of_isField _
    (MulEquiv.isField (Field.toIsField k) (Polynomial.quotientSpanXSubCAlgEquiv a).toMulEquiv)

instance isMaximal_X_sub_C_inst (a : k) : (Ideal.span {X - C a} : Ideal k[X]).IsMaximal :=
  isMaximal_X_sub_C a

/-- The residue field of `k[X]_{(X−a)}` is `k`. -/
lemma res_surj_X_sub_C (a : k) :
    haveI := isMaximal_X_sub_C a
    Function.Surjective (algebraMap k
      (IsLocalRing.ResidueField (Localization.AtPrime (Ideal.span {X - C a} : Ideal k[X])))) := by
  haveI := isMaximal_X_sub_C a
  set 𝔪 : Ideal k[X] := Ideal.span {X - C a}
  intro t
  obtain ⟨r, hr⟩ := Ideal.algebraMap_residueField_surjective 𝔪 t
  refine ⟨r.eval a, ?_⟩
  rw [← hr, IsScalarTower.algebraMap_apply k k[X] 𝔪.ResidueField, ← sub_eq_zero, ← map_sub]
  have hm : r - C (r.eval a) ∈ 𝔪 := Ideal.mem_span_singleton.mpr (X_sub_C_dvd_sub_C_eval)
  change IsLocalRing.residue _ (algebraMap k[X] (Localization.AtPrime 𝔪) _) = 0
  rw [IsLocalRing.residue_eq_zero_iff]
  refine (IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔪 _).mpr ?_
  rw [← neg_sub, Polynomial.algebraMap_eq]
  exact 𝔪.neg_mem hm


variable (A : Type u) [CommRing A] [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] (a : k)

/-- The local ring `k[X]_{(X−a)}`. -/
abbrev Tloc : Type u := Localization.AtPrime (Ideal.span {X - C a} : Ideal k[X])
/-- `A_{(X−a)}`, the chart ring localized over `k[X]_{(X−a)}`. -/
abbrev Bloc : Type u :=
  Localization (Algebra.algebraMapSubmonoid A (Ideal.span {X - C a} : Ideal k[X]).primeCompl)

instance : IsScalarTower k (Tloc a) (Bloc A a) :=
  IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k k[X] (Tloc a), ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply k A (Bloc A a), IsScalarTower.algebraMap_apply k[X] A (Bloc A a),
      IsScalarTower.algebraMap_apply k k[X] A]

instance [Module.Finite k[X] A] [Module.Free k[X] A] : Module.Free (Tloc a) (Bloc A a) :=
  Module.Free.of_basis ((Module.Free.chooseBasis k[X] A).localizationLocalization (Tloc a)
    (Ideal.span {X - C a} : Ideal k[X]).primeCompl (Bloc A a))

instance [Module.Finite k[X] A] [Module.Free k[X] A] : Module.Finite (Tloc a) (Bloc A a) :=
  Module.Finite.of_basis ((Module.Free.chooseBasis k[X] A).localizationLocalization (Tloc a)
    (Ideal.span {X - C a} : Ideal k[X]).primeCompl (Bloc A a))

omit [IsScalarTower k k[X] A] in
lemma locCyc_bloc (hA : LocCyc k A) : LocCyc k (Bloc A a) :=
  hA.of_isLocalization (Algebra.algebraMapSubmonoid A (Ideal.span {X - C a} : Ideal k[X]).primeCompl)


section final
variable [IsAlgClosed k] [Module.Finite k[X] A] [Module.Free k[X] A]

/-- **Local monogenicity (handoff item 2)**: `A_{(X−a)} = k[X]_{(X−a)}[θ]`. -/
theorem exists_gen_bloc (hA : LocCyc k A) : ∃ θ : Bloc A a, Algebra.adjoin (Tloc a) {θ} = ⊤ :=
  exists_gen_loc (res_surj_X_sub_C a) (locCyc_bloc A a hA)

/-- The generator chosen by `exists_gen_bloc`. -/
def genBloc (hA : LocCyc k A) : Bloc A a := (exists_gen_bloc A a hA).choose

/-- **`A_{(X−a)} ≅ k[X]_{(X−a)}[X]/(f)`, `f` monic** (`f = charpoly θ`). -/
def blocEquiv (hA : LocCyc k A) : AdjoinRoot (cp (Tloc a) (genBloc A a hA)) ≃ₐ[Tloc a] Bloc A a :=
  monoEquiv (Tloc a) (genBloc A a hA) (exists_gen_bloc A a hA).choose_spec

/-- `hcyc` for the monogenic model (input of `kaehlerDualLoc`). -/
theorem locCyc_adjoinRoot (hA : LocCyc k A) :
    LocCyc k (AdjoinRoot (cp (Tloc a) (genBloc A a hA))) :=
  (locCyc_bloc A a hA).of_algEquiv ((blocEquiv A a hA).symm.restrictScalars k)

end final

end ArithCoh.Deligne.A06.LC
