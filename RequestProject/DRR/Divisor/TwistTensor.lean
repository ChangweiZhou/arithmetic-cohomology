module

public import RequestProject.DRR.Divisor.TwistTensorCore

public import RequestProject.DRR.Divisor.NormLine
public import RequestProject.RelativeCanonical.TensorLocalFrames
public import RequestProject.RelativeCanonical.IdealSections

/-!
# CUBE-H4: `N(-D) ≅ 𝒪(-D) ⊗ N`

Let `ι : D ⟶ X` be a closed immersion and `N` a line bundle on `X`. Write
`𝒪(-D) := ker(𝒪_X ⟶ ι_* ι^* 𝒪_X)`, which is the ideal sheaf `I_D` (`twistDownUnitIso`), and
`N(-D) := ker(N ⟶ ι_* ι^* N)`.

* `twistDownTensorIso`: `𝒪(-D) ⊗ N ≅ N(-D)`, induced by multiplication, with the actual sheaf tensor
  product.
* `twistDownIdealTensorIso`: `I_D ⊗ N ≅ N(-D)`.
* `locallyRankOne_twistDown`: `N(-D)` is a line bundle when `N` is and `I_D` is.

Ingredients:
* `kernel_ι_app_injective`, `exists_kernel_section` (now in
  `ProjectiveFiniteness/ModuleSections.lean`): sections of a kernel of `𝒪_X`-modules are the kernel
  of the map on sections.
* `unit_app_smul_eq_zero`: the unit kills `a • s` whenever `ι^♯ a = 0`, since `ι_* ι^* N` is an
  `𝒪_X`-module through `ι^♯`.
* `app_coord_eq_zero_of_unit_app_eq_zero` (**frame lemma**). On an open `U` with
  `t : N|_U ≅ 𝒪_U`, if a section of `N` dies in `ι_* ι^* N` then `ι^♯` kills its `t`-coordinate.
  The proof uses only:
  - the two factorisations of the unit of `(ι⁻¹U).ι ≫ ι = ι ∣_ U ≫ U.ι` (`exists_unit_factor`);
  - the restriction/pullback coherence;
  - the case `N = 𝒪` (`unit_app_unit_comp`).
* `idealMulKernel_app_bijective`: the sectionwise multiplication `Γ(𝒪(-D), W) ⊗ Γ(N, W) ⟶
  Γ(N(-D), W)` is bijective on every open `W` of a trivialising open. Then
  `sheafificationMap_isIso_of_cover` applies.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.RelativeCanonical ArithCoh.ProjectiveFiniteness

namespace ArithCoh.DRR.Divisor

set_option quotPrecheck false in
/-- The unit `F ⟶ f_* f^* F` of the actual pullback/pushforward adjunction. -/
local notation "η" f => (Scheme.Modules.pullbackPushforwardAdjunction f).unit

section TensorIso

open MonoidalCategory
open scoped TensorProduct

variable {X D : Scheme.{0}} (ι : D ⟶ X)

noncomputable local instance : MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

variable (N : X.Modules)

/-- **`N(-D)` is a line bundle** when `N` is and `D` is an effective Cartier divisor. -/
theorem locallyRankOne_twistDown (hI : LocallyRankOne (immersionIdealSheaf ι))
    (hN : LocallyRankOne N) : LocallyRankOne (twistDown ι N) :=
  locallyRankOne_of_iso (twistDownIdealTensorIso ι N hN).symm
    (sheafTensor_locallyRankOne _ _ hI hN)

end TensorIso

end ArithCoh.DRR.Divisor
