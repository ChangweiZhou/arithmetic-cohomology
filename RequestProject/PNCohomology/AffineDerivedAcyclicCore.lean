module

public import RequestProject.PNCohomology.AffineInjectiveShiftCore
public import RequestProject.PNCohomology.AffineLocalizingCechCore
public import RequestProject.PNCohomology.AffineInjectiveQuotientCore

/-! Original affine injective-quotient and dimension-shift declarations on literal sheaf sections and cohomology groups.
Verification status is recorded by source-bound receipts under verification/.
Positive Cech comparison and finite-model determinant claims are outside this source cut. -/

@[expose] public section
noncomputable section
universe u v w

namespace ArithCoh.AffineAcyclic

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian Limits
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves

variable {X : Scheme.{u}}

variable [hExt : HasExt.{u} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [EnoughInjectives (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]

/-- **Basic-acyclic sheaves have no higher cohomology on the basic opens of `U`.** -/
theorem Hq_subsingleton_of_basicAcyclic {U : X.Opens} (hU : IsAffineOpen U) (q : ℕ) :
    ∀ (G : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}),
      BasicAcyclic U G → ∀ g : Γ(X, U), Subsingleton (G.H' (q + 1) (X.basicOpen g)) := by
  induction q with
  | zero =>
    intro G hG g
    let S := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    exact H1_subsingleton_of_surjective hS _ (sections_surjective_of_basicAcyclic hU hS hG g)
  | succ q ih =>
    intro G hG g
    let S := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    exact Hsucc_subsingleton_of_injective_quotient hS _ (q + 1)
      (ih S.X₃ (basicAcyclic_quotient hU hS hG) g)

/-- **(A1) Affine acyclicity in all positive degrees.**  If `U` is an affine open and the
`𝒪_X`-module `L` has the localization property on the basic opens of `U`, then
`H^q(U, L) = 0` for every `q > 0` (Mathlib's derived-functor sheaf cohomology). -/
theorem affine_Hq_subsingleton_of_localizesOn {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (hL : LocalizesOn L U) (q : ℕ) (hq : 0 < q) : Subsingleton (@Sheaf.H' _ _ _ _ hExt (modAb L) q U : AddCommGrpCat.{u}) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have := Hq_subsingleton_of_basicAcyclic hU q _ (basicAcyclic_of_localizesOn hU hL) 1
  rwa [Scheme.basicOpen_one] at this

end ArithCoh.AffineAcyclic
