module

public import RequestProject.Mumford.TwistedExtensionCochain
public import RequestProject.Mumford.GeometricExtensionQuasiIso

/-! The twisted finite extension has an actual quasi-isomorphism to the original geometric middle. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex

namespace ArithCoh.Mumford.GeometricExtensionComparison
open TwistedExtensionCochain

variable {R : Type} [CommRing R]
  (S : ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ))
  {P Q : CochainComplex (ModuleCat.{0} R) ℤ}
  (τ : Cocycle Q P 1) (a : P ⟶ S.X₁) (b : Q ⟶ S.X₃)
  (β : Cochain Q S.X₂ 0)
  (hβ : δ 0 1 β = (τ.postcomp (a ≫ S.f) : Cochain Q S.X₂ 1))

def middleMap : middleComplex τ ⟶ S.X₂ where
  f n := ModuleCat.ofHom (((a ≫ S.f).f n).hom.coprod (β.v n n (add_zero n)).hom)
  comm' i j hij := by
    obtain rfl : j = i + 1 := hij.symm
    have hb := Cochain.congr_v hβ i (i + 1) rfl
    rw [δ_v 0 1 rfl _ i (i + 1) rfl i (i + 1) (by omega) rfl] at hb
    simp only [Int.negOnePow_one, Units.neg_smul, one_smul, ← sub_eq_add_neg,
      Cocycle.postcomp, Cocycle.mk, Cochain.comp_zero_cochain_v,
      Cochain.ofHom_v] at hb
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hb' := congrArg (fun f : Q.X i ⟶ S.X₂.X (i + 1) => f x.2) hb
    have ha' := congrArg (fun f : P.X i ⟶ S.X₂.X (i + 1) => f x.1)
      ((a ≫ S.f).comm i (i + 1))
    change S.X₂.d i (i + 1) (β.v i i (add_zero i) x.2) -
      β.v (i + 1) (i + 1) (add_zero (i + 1)) (Q.d i (i + 1) x.2) =
      (a ≫ S.f).f (i + 1) ((τ : Cochain Q P 1).v i (i + 1) rfl x.2) at hb'
    change S.X₂.d i (i + 1) ((a ≫ S.f).f i x.1) =
      (a ≫ S.f).f (i + 1) (P.d i (i + 1) x.1) at ha'
    simp only [middleComplex, CochainComplex.of_d, middleDifferential,
      ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply]
    change S.X₂.d i (i + 1) ((a ≫ S.f).f i x.1 + β.v i i (add_zero i) x.2) =
      (a ≫ S.f).f (i + 1)
        (P.d i (i + 1) x.1 + (τ : Cochain Q P 1).v i (i + 1) rfl x.2) +
      β.v (i + 1) (i + 1) (add_zero (i + 1)) (Q.d i (i + 1) x.2)
    rw [map_add, map_add, ha', (sub_eq_iff_eq_add).mp hb', add_assoc]

variable (hq : β.comp (Cochain.ofHom S.g) (add_zero 0) = Cochain.ofHom b)

def sequenceMap : middleSequence τ ⟶ S where
  τ₁ := a
  τ₂ := middleMap S τ a β hβ
  τ₃ := b
  comm₁₂ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (a ≫ S.f).f n x = (a ≫ S.f).f n x + β.v n n (add_zero n) 0
    simp
  comm₂₃ := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hq' := Cochain.congr_v hq n n (add_zero n)
    simp only [Cochain.comp_zero_cochain_v, Cochain.ofHom_v] at hq'
    have hz := congrArg (fun f : S.X₁.X n ⟶ S.X₃.X n => f (a.f n x.1))
      (congrArg (fun f : S.X₁ ⟶ S.X₃ => f.f n) S.zero)
    change S.g.f n ((a ≫ S.f).f n x.1 + β.v n n (add_zero n) x.2) = b.f n x.2
    rw [map_add]
    change S.g.f n (S.f.f n (a.f n x.1)) + S.g.f n (β.v n n (add_zero n) x.2) =
      b.f n x.2
    change S.g.f n (S.f.f n (a.f n x.1)) = 0 at hz
    rw [hz, zero_add]
    exact congrArg (fun f : Q.X n ⟶ S.X₃.X n => f x.2) hq'

include b hq in
/-- The middle quasi-isomorphism is proved from the original exact geometric row. -/
theorem middleMap_quasiIso (hS : S.ShortExact) [QuasiIso a] [QuasiIso b] :
    QuasiIso (middleMap S τ a β hβ) := by
  letI : QuasiIso (sequenceMap S τ a b β hβ hq).τ₁ := by change QuasiIso a; infer_instance
  letI : QuasiIso (sequenceMap S τ a b β hβ hq).τ₃ := by change QuasiIso b; infer_instance
  exact GeometricExtensionQuasiIso.middle_quasiIso (sequenceMap S τ a b β hβ hq)
    (middleSequence_shortExact τ) hS

variable [∀ n : ℤ, CategoryTheory.Projective (Q.X n)] [Q.IsKProjective]
  [QuasiIso a] [QuasiIso b]

/-- The connecting cocycle, correction and middle comparison are all produced
internally from the original short exact sequence and its finite end models. -/
theorem exists_geometricExtensionModel (hS : S.ShortExact) :
    ∃ (τ : Cocycle Q P 1) (F : middleComplex τ ⟶ S.X₂), QuasiIso F ∧
      leftInclusion τ ≫ F = a ≫ S.f ∧ F ≫ S.g = rightProjection τ ≫ b := by
  obtain ⟨τ, β, hq, hβ⟩ := GeometricExtensionCocycle.exists_correctedLift S hS b a
  let φ := sequenceMap S τ a b β hβ hq
  exact ⟨τ, φ.τ₂, middleMap_quasiIso S τ a b β hβ hq hS, φ.comm₁₂.symm, φ.comm₂₃⟩

end ArithCoh.Mumford.GeometricExtensionComparison
