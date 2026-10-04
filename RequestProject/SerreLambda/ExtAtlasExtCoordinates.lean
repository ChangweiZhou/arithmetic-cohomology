module

public import RequestProject.SerreLambda.ExtAtlasExtRestriction

/-! Actual Yoneda coordinates on the common geometric Ext module. The
transition is derived from the proved matrix action on those Ext classes. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section Rings
variable {B : Type} [CommRing B] {n : ℕ}

/-- The original Ext coordinates change by the actual equation determinant. -/
theorem equationExtQuotientAtIdeal_matrix (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ b, g b = ∑ d, a b d * f d)
    (e : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n) :
    equationExtQuotientAtIdeal g hg I hgI e =
      Ideal.Quotient.mk I a.det * equationExtQuotientAtIdeal f hf I hfI e := by
  letI : Module (B ⧸ I) (Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n) :=
    quotientExtModule I (ModuleCat.of B B) n
  let r := equationExtQuotientAtIdeal f hf I hfI e
  have hx : e = r • equationExtGeneratorAtIdeal f hf I hfI := by
    apply (equationExtQuotientAtIdeal f hf I hfI).injective
    rw [map_smul, equationExtQuotientAtIdeal_generator]
    simp [r]
  have hgen : equationExtGeneratorAtIdeal f hf I hfI =
      Ideal.Quotient.mk I a.det • equationExtGeneratorAtIdeal g hg I hgI :=
    equationExtGeneratorAtIdeal_matrix f g hf hg I hfI hgI a ha
  conv_lhs => rw [hx, hgen, map_smul, map_smul, equationExtQuotientAtIdeal_generator]
  simp only [smul_eq_mul, mul_one]
  exact mul_comm _ _

/-- The common-ideal comparison retains the verified exterior-adapter sign. -/
theorem equationExtConormalAtIdeal_coordinate (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hfI : familyIdeal f = I)
    (e : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) n) :
    dualDeterminantFrame (ExtEquationChange.regularConormalBasisOfIdeal f hf I hfI)
        (equationExtConormalAtIdeal f hf I hfI e) =
      (-1 : B ⧸ I) ^ (n * (n - 1) / 2) * equationExtQuotientAtIdeal f hf I hfI e := by
  subst I
  exact equationExtConormalEquiv_coordinate f hf e

end Rings

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- Equality of the actual overlap ideals supplies an actual equation matrix. -/
theorem atlasEquationMatrix_exists (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    ∃ a : Matrix (Fin c) (Fin c) Γ(Y, V),
      ∀ b, atlasEquationFamilyOn A j hj b = ∑ d, a b d * atlasEquationFamilyOn A k hk d := by
  classical
  have hm (b : Fin c) : atlasEquationFamilyOn A j hj b ∈ familyIdeal (atlasEquationFamilyOn A k hk) := by
    rw [atlasEquationFamilyOn_ideal A k hV hk, ← atlasEquationFamilyOn_ideal A j hV hj]
    exact Ideal.subset_span ⟨b, rfl⟩
  have hx (b : Fin c) : ∃ a : Fin c → Γ(Y, V),
      ∑ d, a d * atlasEquationFamilyOn A k hk d = atlasEquationFamilyOn A j hj b := by
    simpa only [smul_eq_mul] using
      (Submodule.mem_span_range_iff_exists_fun Γ(Y, V)).mp (hm b)
  choose a ha using hx
  exact ⟨a, fun b => (ha b).symm⟩

/-- A coefficient matrix obtained from the actual common embedding ideal. -/
def atlasEquationMatrix (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    Matrix (Fin c) (Fin c) Γ(Y, V) :=
  (atlasEquationMatrix_exists A j k hV hj hk).choose

theorem atlasEquationMatrix_spec (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) (b : Fin c) :
    atlasEquationFamilyOn A j hj b =
      ∑ d, atlasEquationMatrix A j k hV hj hk b d * atlasEquationFamilyOn A k hk d :=
  (atlasEquationMatrix_exists A j k hV hj hk).choose_spec b

/-- The genuine common-open Ext coordinates obey the actual chosen equation matrix. -/
theorem atlasExtQuotientCoordinate_transition (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k)
    (e : Ext (ModuleCat.of Γ(Y, V) (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (ModuleCat.of Γ(Y, V) Γ(Y, V)) c) :
    equationExtQuotientAtIdeal (atlasEquationFamilyOn A j hj)
        (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
        (atlasEquationFamilyOn_ideal A j hV hj) e =
      Ideal.Quotient.mk _ (atlasEquationMatrix A j k hV hj hk).det *
        equationExtQuotientAtIdeal (atlasEquationFamilyOn A k hk)
          (atlasEquationFamilyOn_regular A k hV hk) (RingHom.ker (i.app V).hom)
          (atlasEquationFamilyOn_ideal A k hV hk) e :=
  equationExtQuotientAtIdeal_matrix (atlasEquationFamilyOn A k hk) (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_regular A k hV hk) (atlasEquationFamilyOn_regular A j hV hj)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A k hV hk)
    (atlasEquationFamilyOn_ideal A j hV hj) (atlasEquationMatrix A j k hV hj hk)
    (atlasEquationMatrix_spec A j k hV hj hk) e

end ArithCoh.SerreLambda
