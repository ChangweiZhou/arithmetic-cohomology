import SourcePolymorphisms
import SourceCategoryIsomorphisms

/-!
# The specified IPL path and its full-poly-isomorphism ambiguity

Source: IUT III Remark 3.10.2, p.152, and Remark 3.11.1(iii), pp.160-161.
The IPL path traverses the inverses of the first two lower arrows, the first
vertical arrow, and the three upper arrows. This file proves the exact
categorical identity for a coherent source diagram and separately calculates
the set of all independently chosen isomorphism composites.

These are diagram lemmas, including their specialization to IUT I Section 0's
actual natural-isomorphism classes of categorical equivalences. They do not
provide the arithmetic prime-strip diagram or prove its source squares. Full
poly-isomorphism composition retains all endpoint automorphisms; it is never
identified with one coherent representative.
-/

universe v u

namespace Iut.SourceFaithful.SourceIPLPath

open CategoryTheory
open Iut.SourceFaithful.SourcePolymorphisms

variable {C : Type u} [Category.{v} C]
variable {Env Gau LGP Lgp Env' Gau' LGP' Lgp' : C}

/-- The traversal is exactly the one specified in Remark 3.11.1(iii). -/
def coherentPath (a : Env ≅ Gau) (b : Gau ≅ LGP) (ke : Env ⟶ Env')
    (a' : Env' ⟶ Gau') (b' : Gau' ⟶ LGP') (c' : LGP' ⟶ Lgp') : LGP ⟶ Lgp' :=
  b.inv ≫ a.inv ≫ ke ≫ a' ≫ b' ≫ c'

/-- Three coherent squares identify the path without erasing any independent
choice of automorphism in a full poly-isomorphism. -/
theorem coherentPath_eq (a : Env ≅ Gau) (b : Gau ≅ LGP)
    (c : LGP ⟶ Lgp) (ke : Env ⟶ Env') (kg : Gau ⟶ Gau')
    (kL : LGP ⟶ LGP') (kl : Lgp ⟶ Lgp')
    (a' : Env' ⟶ Gau') (b' : Gau' ⟶ LGP') (c' : LGP' ⟶ Lgp')
    (h1 : ke ≫ a' = a.hom ≫ kg) (h2 : kg ≫ b' = b.hom ≫ kL)
    (h3 : kL ≫ c' = c ≫ kl) : coherentPath a b ke a' b' c' = c ≫ kl := by
  apply (cancel_epi b.hom).1
  apply (cancel_epi a.hom).1
  have h : ke ≫ a' ≫ b' ≫ c' = a.hom ≫ b.hom ≫ c ≫ kl := by
    calc
      ke ≫ a' ≫ b' ≫ c' = (ke ≫ a') ≫ b' ≫ c' := by simp only [Category.assoc]
      _ = (a.hom ≫ kg) ≫ b' ≫ c' := by rw [h1]
      _ = a.hom ≫ (kg ≫ b') ≫ c' := by simp only [Category.assoc]
      _ = a.hom ≫ (b.hom ≫ kL) ≫ c' := by rw [h2]
      _ = a.hom ≫ b.hom ≫ (kL ≫ c') := by simp only [Category.assoc]
      _ = a.hom ≫ b.hom ≫ c ≫ kl := by rw [h3]
  simpa [coherentPath, ← Category.assoc] using h

/-- The FULL path: all isomorphisms at every leg, not one independently chosen
representative with its automorphism ambiguity forgotten. -/
def fullPath (Env Gau LGP Env' Gau' LGP' Lgp' : C) : PolyHom LGP Lgp' :=
  comp (inverse (fullPolyIso Gau LGP))
    (comp (inverse (fullPolyIso Env Gau))
      (comp (fullPolyIso Env Env')
        (comp (fullPolyIso Env' Gau')
          (comp (fullPolyIso Gau' LGP') (fullPolyIso LGP' Lgp')))))

/-- The full path is the full collection of endpoint isomorphisms. In
particular, this result is not equality with the singleton coherent path. -/
theorem fullPath_eq_full (a : Env ≅ Gau) (b : Gau ≅ LGP) (ke : Env ≅ Env')
    (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP') :
    fullPath Env Gau LGP Env' Gau' LGP' Lgp' = fullPolyIso LGP Lgp' := by
  unfold fullPath
  rw [inverse_fullPolyIso, inverse_fullPolyIso,
    fullPolyIso_comp_fullPolyIso b', fullPolyIso_comp_fullPolyIso a',
    fullPolyIso_comp_fullPolyIso ke, fullPolyIso_comp_fullPolyIso a.symm,
    fullPolyIso_comp_fullPolyIso b.symm]

/-- EVERY endpoint automorphism remains represented after composing with any
given endpoint isomorphism. No singleton cancellation is used. -/
theorem endpoint_automorphism_retained (a : Env ≅ Gau) (b : Gau ≅ LGP)
    (ke : Env ≅ Env') (a' : Env' ≅ Gau') (b' : Gau' ≅ LGP')
    (e : LGP ≅ Lgp') (rho : Lgp' ≅ Lgp') :
    (e ≪≫ rho).hom ∈ fullPath Env Gau LGP Env' Gau' LGP' Lgp' := by
  rw [fullPath_eq_full a b ke a' b']
  exact ⟨e ≪≫ rho, rfl⟩

end Iut.SourceFaithful.SourceIPLPath
