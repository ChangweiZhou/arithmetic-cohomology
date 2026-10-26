module

public import RequestProject.PNCohomology.LocalizingExact
public import RequestProject.PNCohomology.SheafCech
public import RequestProject.Projective.TildeVanishing
public import RequestProject.SheafCohomology.H2Vanishing
public import RequestProject.PNCohomology.AffineBasicCechCore
public import RequestProject.PNCohomology.AffineDerivedAcyclicCore
public import RequestProject.PNCohomology.AffineInjectiveQuotientCore
public import RequestProject.PNCohomology.AffineInjectiveSectionsCore
public import RequestProject.PNCohomology.AffineInjectiveShiftCore
public import RequestProject.PNCohomology.AffineLocalizingCechCore

/-!
# Iteration 3 (IV): affine acyclicity in all positive degrees

**Main theorem (A1).**  `affine_Hq_subsingleton_of_localizesOn`: for an affine open `U` of a scheme
`X` and an `𝒪_X`-module `L` with the localization property on the basic opens of `U`
(`LocalizesOn L U`, Round 4E), `H^q(U, L) = 0` for **every** `q > 0`, in Mathlib's
derived-functor sheaf cohomology `Sheaf.H'`.

Proof (a Cartan-type dimension shift; no spectral sequence):

1. `BasicAcyclic U G`: the Čech complexes of `G` on all finite covers of basic opens `D(g) ⊆ U`
   by basic opens `D(f_k)` are exact in positive degrees.
2. `basicAcyclic_of_localizesOn`: a localizing module is `BasicAcyclic`, by the all-degree algebraic
   theorem `exactAt_of_localizing` (partition of unity).
3. `sections_surjective_of_basicAcyclic`: for `0 → G → I → Q → 0` with `I` injective and `G`
   basic-acyclic, `I(D(g)) → Q(D(g))` is onto (local lifts, the degree-1 Čech exactness of `G`, and
   degree-0 gluing for the flasque sheaf `I`).
4. `basicAcyclic_quotient`: then `Q` is again basic-acyclic (snake argument on Čech complexes,
   using that injective sheaves are Čech-acyclic in all degrees, `injective_exactAt`).
5. Induction on `q`: `H¹(D(g), G) = 0` by 3, and `H^{q+1}(D(g), G) ← H^q(D(g), Q)` is onto.

Corollary: `tilde_Hq_subsingleton`: `H^q(Spec A, M~) = 0` for all `q > 0` and every `A`-module `M`.
-/

@[expose] public section

noncomputable section

universe u v w

namespace ArithCoh.AffineAcyclic

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian Limits
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves

/-! ### Dimension shift in all degrees -/

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

end General

variable {X : Scheme.{u}}

/-! ### Basic opens -/

/-! ### Step 2: localizing modules are basic-acyclic -/

attribute [local instance] modSysModule

/-! ### Step 3: surjectivity on sections over basic opens -/

section ShortExact

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})}

/-! ### Step 4: the quotient by an injective is again basic-acyclic -/

end ShortExact

/-! ### Step 5: the induction -/

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [EnoughInjectives (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]

/-- **(A1) Affine acyclicity in all positive degrees.**  If `U` is an affine open and the
`𝒪_X`-module `L` has the localization property on the basic opens of `U`, then
`H^q(U, L) = 0` for every `q > 0` (Mathlib's derived-functor sheaf cohomology). -/
theorem affine_Hq_subsingleton_of_localizesOn {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (hL : LocalizesOn L U) (q : ℕ) (hq : 0 < q) : Subsingleton ((modAb L).H' q U) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have := Hq_subsingleton_of_basicAcyclic hU q _ (basicAcyclic_of_localizesOn hU hL) 1
  rwa [Scheme.basicOpen_one] at this

/-- **Corollary.** `H^q(Spec A, M~) = 0` for every `q > 0` and every `A`-module `M`. -/
theorem tilde_Hq_subsingleton {A : CommRingCat.{u}} (M : ModuleCat.{u} A) (q : ℕ) (hq : 0 < q) :
    Subsingleton ((modAb (tilde M)).H' q ⊤) :=
  affine_Hq_subsingleton_of_localizesOn (X := Spec A) (isAffineOpen_top (Spec A))
    (tilde_localizesOn M) q hq

end ArithCoh.AffineAcyclic
