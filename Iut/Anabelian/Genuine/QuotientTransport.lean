import Pi1.Orbicurve.GaloisPi1

/-!
The actual GaloisPi1 quotients for the SAME closed subgroup and equal inertia
sets. The equivalence is built from the existing identity-induced quotient
maps. Equality to the canonical whole-equivalence transport is a theorem.
The representative rule supports computation through canonical equality transport.
-/
noncomputable section
set_option Elab.async false
universe u
namespace GaloisPi1

variable {P Ω : Type u} [Field P] [Field Ω] [Algebra P Ω] [IsGalois P Ω]
variable {H : Subgroup (Ω ≃ₐ[P] Ω)}
variable (hH : IsClosed (H : Set (Ω ≃ₐ[P] Ω)))
variable {S0 S1 : Set (Ω ≃ₐ[P] Ω)} (h : S1 = S0)

/-- Explicit identity-induced maps in both directions on the actual quotients. -/
def equivOfSetEq : GaloisPi1.pi1 H S0 hH ≃ₜ* GaloisPi1.pi1 H S1 hH := by
  let h01 : S0 ⊆ S1 := fun _ hx => h.symm ▸ hx
  let h10 : S1 ⊆ S0 := fun _ hx => h ▸ hx
  let f := GaloisPi1.pi1Map hH hH (le_refl H) h01
  let g := GaloisPi1.pi1Map hH hH (le_refl H) h10
  refine
    { toFun := f
      invFun := g
      map_mul' := f.map_mul
      continuous_toFun := GaloisPi1.continuous_pi1Map hH hH (le_refl H) h01
      continuous_invFun := GaloisPi1.continuous_pi1Map hH hH (le_refl H) h10
      left_inv := ?_
      right_inv := ?_ }
  · intro a
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
    change GaloisPi1.pi1Map hH hH (le_refl H) h10
      (GaloisPi1.pi1Map hH hH (le_refl H) h01 (QuotientGroup.mk s)) = QuotientGroup.mk s
    rw [GaloisPi1.pi1Map_mk, GaloisPi1.pi1Map_mk]
    rfl
  · intro a
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
    change GaloisPi1.pi1Map hH hH (le_refl H) h01
      (GaloisPi1.pi1Map hH hH (le_refl H) h10 (QuotientGroup.mk s)) = QuotientGroup.mk s
    rw [GaloisPi1.pi1Map_mk, GaloisPi1.pi1Map_mk]
    rfl

/-- This is the SAME representative, not a freely chosen quotient isomorphism. -/
theorem equivOfSetEq_mk (s : H) :
    equivOfSetEq hH h (QuotientGroup.mk s) = QuotientGroup.mk s := by
  change GaloisPi1.pi1Map (S := S0) (S' := S1) hH hH (le_refl H)
    (fun _ hx => h.symm ▸ hx) (QuotientGroup.mk s : H ⧸ GaloisPi1.kernel H S0) = _
  rw [GaloisPi1.pi1Map_mk]
  rfl

/-- The original-form canonical transport along equality of the inertia sets. -/
def canonicalEquivOfSetEq : GaloisPi1.pi1 H S0 hH ≃ₜ* GaloisPi1.pi1 H S1 hH := by
  rw [h]

/-- The explicit quotient equivalence equals the canonical equality transport. -/
theorem equivOfSetEq_eq_canonical : equivOfSetEq hH h = canonicalEquivOfSetEq hH h := by
  subst S1
  apply ContinuousMulEquiv.ext
  intro a
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective a
  rw [equivOfSetEq_mk]
  rfl

/-- The canonical transport's computation follows from the explicit map. -/
theorem canonicalEquivOfSetEq_mk (s : H) :
    canonicalEquivOfSetEq hH h (QuotientGroup.mk s) = QuotientGroup.mk s := by
  rw [← equivOfSetEq_eq_canonical]
  exact equivOfSetEq_mk hH h s

end GaloisPi1
