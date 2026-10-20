import SourceIPLPath

/-!
# The IPL link when lower arrows are DEFINED by Kummer conjugation

Exact source operation: IUT III Remark 3.10.2, final paragraph, p.152.
The source does not choose the two horizontal rows independently. For the
actual prime-strips it constructs each lower arrow by conjugating its upper
counterpart with the Kummer isomorphisms. This checks the resulting calculation
without three extra square-commutativity assumptions.

The final equations retain an arbitrary GIVEN whole-strip gluing to a fixed
target and retain all of its automorphism translates. This is the general
categorical calculation explicitly used by the source, NOT a Lean instance
of the arithmetic prime-strip category or of Theorem 3.11. In particular this
file proves no hull, SHE or q-volume comparison and invents no IUT interfaces.
-/

universe u v
namespace Iut.SourceFaithful.KummerDefinedIPL
open CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {Env Gau LGP Lgp Env' Gau' LGP' Lgp' B : C}

/-- The lower horizontal arrow explicitly constructed in Remark 3.10.2. -/
def lower {X Y X' Y' : C} (kx : X ≅ X') (ky : Y ≅ Y')
    (upper : X' ≅ Y') : X ≅ Y := kx ≪≫ upper ≪≫ ky.symm

/-- Its square commutes by construction, rather than an extra assumption. -/
theorem lower_square {X Y X' Y' : C} (kx : X ≅ X') (ky : Y ≅ Y')
    (upper : X' ≅ Y') :
    (lower kx ky upper).hom ≫ ky.hom = kx.hom ≫ upper.hom := by
  simp [lower, Category.assoc]

/-- The exact IPL traversal of Remark 3.11.1(iii), now with the two lower
arrows constructed by the source's conjugation rule. -/
def ipl (ke : Env ≅ Env') (kg : Gau ≅ Gau') (kL : LGP ≅ LGP')
    (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP') (c' : LGP' ≅ Lgp') :
    LGP ≅ Lgp' :=
  (lower kg kL b').symm ≪≫ (lower ke kg a').symm ≪≫ ke ≪≫ a' ≪≫ b' ≪≫ c'

/-- The path reduces to the THIRD Kummer arrow followed by the last upper
arrow, retaining the coherent representatives throughout. -/
theorem ipl_eq (ke : Env ≅ Env') (kg : Gau ≅ Gau') (kL : LGP ≅ LGP')
    (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP') (c' : LGP' ≅ Lgp') :
    ipl ke kg kL a' b' c' = kL ≪≫ c' := by
  ext
  simp [ipl, lower]

/-- Equivalently the lower last arrow followed by the fourth Kummer arrow. -/
theorem ipl_eq_last_lower (ke : Env ≅ Env') (kg : Gau ≅ Gau')
    (kL : LGP ≅ LGP') (kl : Lgp ≅ Lgp')
    (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP') (c' : LGP' ≅ Lgp') :
    ipl ke kg kL a' b' c' = lower kL kl c' ≪≫ kl := by
  rw [ipl_eq]
  ext
  simp [lower, Category.assoc]

/-- The link to the SAME target determined by the GIVEN original gluing. -/
def descendedGluing (ke : Env ≅ Env') (kg : Gau ≅ Gau') (kL : LGP ≅ LGP')
    (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP') (c' : LGP' ≅ Lgp')
    (theta : LGP ≅ B) : Lgp' ≅ B :=
  (ipl ke kg kL a' b' c').symm ≪≫ theta

/-- The original horizontal gluing is recovered, not an independently
selected identification with the target. -/
theorem retains_original_gluing (ke : Env ≅ Env') (kg : Gau ≅ Gau')
    (kL : LGP ≅ LGP') (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP')
    (c' : LGP' ≅ Lgp') (theta : LGP ≅ B) :
    ipl ke kg kL a' b' c' ≪≫ descendedGluing ke kg kL a' b' c' theta = theta := by
  ext
  simp [descendedGluing, Category.assoc]

/-- The SAME given gluing, computed using the simplified source path. -/
theorem descendedGluing_eq (ke : Env ≅ Env') (kg : Gau ≅ Gau')
    (kL : LGP ≅ LGP') (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP')
    (c' : LGP' ≅ Lgp') (theta : LGP ≅ B) :
    descendedGluing ke kg kL a' b' c' theta = c'.symm ≪≫ kL.symm ≪≫ theta := by
  rw [descendedGluing, ipl_eq]
  ext
  simp [Category.assoc]

/-- Every automorphism of the fixed target is retained. -/
theorem descendedGluing_target_aut (ke : Env ≅ Env') (kg : Gau ≅ Gau')
    (kL : LGP ≅ LGP') (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP')
    (c' : LGP' ≅ Lgp') (theta : LGP ≅ B) (rho : B ≅ B) :
    descendedGluing ke kg kL a' b' c' (theta ≪≫ rho) =
      descendedGluing ke kg kL a' b' c' theta ≪≫ rho := by
  ext
  simp [descendedGluing]

/-- Transport acts on the entire type of isomorphisms, not a selected link. -/
def gluingEquiv (ke : Env ≅ Env') (kg : Gau ≅ Gau')
    (kL : LGP ≅ LGP') (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP')
    (c' : LGP' ≅ Lgp') : (LGP ≅ B) ≃ (Lgp' ≅ B) where
  toFun := descendedGluing ke kg kL a' b' c'
  invFun theta := ipl ke kg kL a' b' c' ≪≫ theta
  left_inv theta := retains_original_gluing ke kg kL a' b' c' theta
  right_inv theta := by
    ext
    simp [descendedGluing, Category.assoc]

/-- Simultaneous changes of all three endpoint representatives preserve the
SAME linked diagram. In an arithmetic application the source's equivariance
assertions must supply exactly this simultaneous transformation law. -/
theorem linked_diagram_equivariant {S T : C} (p : S ≅ T) (theta : S ≅ B)
    (alpha : S ≅ S) (beta : T ≅ T) (gamma : B ≅ B) :
    (alpha.symm ≪≫ p ≪≫ beta).symm ≪≫ (alpha.symm ≪≫ theta ≪≫ gamma) =
      beta.symm ≪≫ (p.symm ≪≫ theta) ≪≫ gamma := by
  ext
  simp [Category.assoc]

end Iut.SourceFaithful.KummerDefinedIPL
