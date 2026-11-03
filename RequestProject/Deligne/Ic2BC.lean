import RequestProject.Deligne.Ic2BCLines

/-!
# Base change of `I c²` lines and of the additivity `ic2Add` (§9 inputs, F4b)

For base-change maps (`IsBaseChange S`) `αE : λE → λE_S`, `αO`, `αD`, …:
* `redBC`, `detBC`, `ic2BC`, `pairLineBC`: the base-change maps of `redLine`, `detLine`, `ic2`,
  `pairLine` (C's `homMap` over `powMap`/`tensorMap`); all are base changes
  (`redBC_isBaseChange`, `detBC_isBaseChange`, `ic2BC_isBaseChange`, `pairLineBC_isBaseChange`, from
  `homMap_isBaseChange`).
* `compat_redAdd`, `compat_detAdd`, `compat_homSplitP`.
* **`compat_ic2Add`**: if `aS : λE_S ≃ λE'_S ⊗ λE''_S` is compatible with `a`, then
  `ic2Add aS` is compatible with `ic2Add a` along `ic2BC` and
  `(ic2BC' ⊗ ic2BC'') ⊗ pairLineBC`; **`ic2Add_isoBC`**: `ic2Add aS` is the base change `isoBC` of
  `ic2Add a` (unique by `compat_unique`).

General: any commutative rings `R → S`, invertible lines.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.BC

open ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R] {S : Type u} [CommRing S] [Algebra R S]
  {LE LE' LE'' LO LD LD' LD'' : Type u} [AddCommGroup LE] [Module R LE] [AddCommGroup LE']
  [Module R LE'] [AddCommGroup LE''] [Module R LE''] [AddCommGroup LO] [Module R LO]
  [AddCommGroup LD] [Module R LD] [AddCommGroup LD'] [Module R LD'] [AddCommGroup LD'']
  [Module R LD''] [Module.Invertible R LE] [Module.Invertible R LE'] [Module.Invertible R LE'']
  [Module.Invertible R LO] [Module.Invertible R LD] [Module.Invertible R LD']
  [Module.Invertible R LD'']
  {XE XE' XE'' XO XD XD' XD'' : Type u}
  [AddCommGroup XE] [Module R XE] [Module S XE] [IsScalarTower R S XE] [Module.Invertible S XE]
  [AddCommGroup XE'] [Module R XE'] [Module S XE'] [IsScalarTower R S XE']
  [Module.Invertible S XE']
  [AddCommGroup XE''] [Module R XE''] [Module S XE''] [IsScalarTower R S XE'']
  [Module.Invertible S XE'']
  [AddCommGroup XO] [Module R XO] [Module S XO] [IsScalarTower R S XO] [Module.Invertible S XO]
  [AddCommGroup XD] [Module R XD] [Module S XD] [IsScalarTower R S XD] [Module.Invertible S XD]
  [AddCommGroup XD'] [Module R XD'] [Module S XD'] [IsScalarTower R S XD']
  [Module.Invertible S XD']
  [AddCommGroup XD''] [Module R XD''] [Module S XD''] [IsScalarTower R S XD'']
  [Module.Invertible S XD'']
  {αE : LE →ₗ[R] XE} {αE' : LE' →ₗ[R] XE'} {αE'' : LE'' →ₗ[R] XE''} {αO : LO →ₗ[R] XO}
  {αD : LD →ₗ[R] XD} {αD' : LD' →ₗ[R] XD'} {αD'' : LD'' →ₗ[R] XD''}

/-- Base change of `λ(v − 𝒪^r) = Hom(λ𝒪^{⊗r}, λv)`. -/
abbrev redBC (hO : IsBaseChange S αO) (αE : LE →ₗ[R] XE) (r : ℕ) :
    redLine R LE LO r →ₗ[R] redLine S XE XO r :=
  homMap (powMap_isBaseChange hO r) αE

omit [Module.Invertible R LE] [Module.Invertible S XE] [Module.Invertible S XO] in
lemma redBC_isBaseChange (hO : IsBaseChange S αO) (hE : IsBaseChange S αE) (r : ℕ) :
    IsBaseChange S (redBC hO αE r) :=
  homMap_isBaseChange (powMap_isBaseChange hO r) hE

/-- Base change of `λ(det v − 𝒪) = Hom(λ𝒪, λ det v)`. -/
abbrev detBC (hO : IsBaseChange S αO) (αD : LD →ₗ[R] XD) : detLine R LO LD →ₗ[R] detLine S XO XD :=
  homMap hO αD

omit [Module.Invertible R LD] [Module.Invertible S XO] [Module.Invertible S XD] in
lemma detBC_isBaseChange (hO : IsBaseChange S αO) (hD : IsBaseChange S αD) :
    IsBaseChange S (detBC hO αD) :=
  homMap_isBaseChange hO hD

/-- Base change of `I c² = Hom(redLine, detLine)`. -/
abbrev ic2BC (hO : IsBaseChange S αO) (hE : IsBaseChange S αE) (αD : LD →ₗ[R] XD) (r : ℕ) :
    ic2 R LE LO LD r →ₗ[R] ic2 S XE XO XD r :=
  homMap (redBC_isBaseChange hO hE r) (detBC hO αD)

omit [Module.Invertible R LD] [Module.Invertible S XE] [Module.Invertible S XO]
  [Module.Invertible S XD] in
lemma ic2BC_isBaseChange (hO : IsBaseChange S αO) (hE : IsBaseChange S αE)
    (hD : IsBaseChange S αD) (r : ℕ) : IsBaseChange S (ic2BC hO hE αD r) :=
  homMap_isBaseChange (redBC_isBaseChange hO hE r) (detBC_isBaseChange hO hD)

/-- Base change of `⟨det E', det E''⟩ = Hom(λD' ⊗ λD'', λD ⊗ λO)`. -/
abbrev pairLineBC (αO : LO →ₗ[R] XO) (hD' : IsBaseChange S αD') (hD'' : IsBaseChange S αD'')
    (αD : LD →ₗ[R] XD) : pairLine R LO LD LD' LD'' →ₗ[R] pairLine S XO XD XD' XD'' :=
  homMap (tensorMap_isBaseChange hD' hD'') (tensorMap (S := S) αD αO)

omit [Module.Invertible R LO] [Module.Invertible R LD] [Module.Invertible S XO]
  [Module.Invertible S XD] [Module.Invertible S XD'] [Module.Invertible S XD''] in
lemma pairLineBC_isBaseChange (hO : IsBaseChange S αO) (hD : IsBaseChange S αD)
    (hD' : IsBaseChange S αD') (hD'' : IsBaseChange S αD'') :
    IsBaseChange S (pairLineBC αO hD' hD'' αD) :=
  homMap_isBaseChange (tensorMap_isBaseChange hD' hD'') (tensorMap_isBaseChange hD hO)

variable {r' r'' : ℕ}

omit [Module.Invertible R LE] [Module.Invertible S XE] in
theorem compat_redAdd (hO : IsBaseChange S αO) {a : LE ≃ₗ[R] LE' ⊗[R] LE''}
    {aS : XE ≃ₗ[S] XE' ⊗[S] XE''} (ha : Compat αE (tensorMap (S := S) αE' αE'') a aS) :
    Compat (redBC hO αE (r' + r'')) (tensorMap (S := S) (redBC hO αE' r') (redBC hO αE'' r''))
      (redAdd a) (redAdd aS) := by
  unfold redAdd
  exact compat_trans (compat_arrowCongr (powMap_isBaseChange hO (r' + r''))
      (tensorMap_isBaseChange (powMap_isBaseChange hO r') (powMap_isBaseChange hO r''))
      (compat_symm (compat_mulEquiv r' r'')) ha)
    (compat_symm (compat_tH (powMap_isBaseChange hO r') (powMap_isBaseChange hO r'')))

theorem compat_detAdd (hO : IsBaseChange S αO) (hD' : IsBaseChange S αD')
    (hD'' : IsBaseChange S αD'') :
    Compat (detBC hO αD) (tensorMap (S := S) (tensorMap (S := S) (detBC hO αD') (detBC hO αD''))
        (pairLineBC αO hD' hD'' αD))
      (detAdd (R := R) (LO := LO) (LD := LD) (LD' := LD') (LD'' := LD''))
      (detAdd (R := S) (LO := XO) (LD := XD) (LD' := XD') (LD'' := XD'')) := by
  unfold detAdd detAddX
  exact compat_trans (compat_cancO hO hO)
    (compat_symm (compat_trans (compat_congr (compat_tH hO hO) compat_refl)
      (compat_compL (tensorMap_isBaseChange hO hO) (tensorMap_isBaseChange hD' hD''))))

section HomSplit

variable {A B C D P A' B' C' D' P' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup P]
  [Module R P] [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C]
  [Module.Invertible R D] [Module.Invertible R P]
  [AddCommGroup A'] [Module R A'] [Module S A'] [IsScalarTower R S A'] [Module.Invertible S A']
  [AddCommGroup B'] [Module R B'] [Module S B'] [IsScalarTower R S B'] [Module.Invertible S B']
  [AddCommGroup C'] [Module R C'] [Module S C'] [IsScalarTower R S C'] [Module.Invertible S C']
  [AddCommGroup D'] [Module R D'] [Module S D'] [IsScalarTower R S D'] [Module.Invertible S D']
  [AddCommGroup P'] [Module R P'] [Module S P'] [IsScalarTower R S P'] [Module.Invertible S P']
  {αA : A →ₗ[R] A'} {αB : B →ₗ[R] B'} {αC : C →ₗ[R] C'} {αD : D →ₗ[R] D'} {αP : P →ₗ[R] P'}

theorem compat_homSplitP (hA : IsBaseChange S αA) (hB : IsBaseChange S αB) :
    Compat (homMap (tensorMap_isBaseChange hA hB)
        (tensorMap (S := S) (tensorMap (S := S) αC αD) αP))
      (tensorMap (S := S) (tensorMap (S := S) (homMap hA αC) (homMap hB αD)) αP)
      (homSplitP A B C D P) (homSplitP A' B' C' D' P') := by
  unfold homSplitP
  exact compat_trans (compat_symm (compat_tP (tensorMap_isBaseChange hA hB)))
    (compat_congr (compat_symm (compat_tH hA hB)) compat_refl)

end HomSplit

/-! Instance shortcuts for `ic2 ⊗ ic2` (the triple tensor products below otherwise exceed the
default instance-synthesis budget). -/

local instance (r' r'' : ℕ) : AddCommGroup (ic2 R LE' LO LD' r' ⊗[R] ic2 R LE'' LO LD'' r'') :=
  inferInstance
local instance (r' r'' : ℕ) : Module R (ic2 R LE' LO LD' r' ⊗[R] ic2 R LE'' LO LD'' r'') :=
  inferInstance
local instance (r' r'' : ℕ) : AddCommGroup (ic2 S XE' XO XD' r' ⊗[S] ic2 S XE'' XO XD'' r'') :=
  inferInstance
local instance (r' r'' : ℕ) : Module S (ic2 S XE' XO XD' r' ⊗[S] ic2 S XE'' XO XD'' r'') :=
  inferInstance
local instance (r' r'' : ℕ) : Module R (ic2 S XE' XO XD' r' ⊗[S] ic2 S XE'' XO XD'' r'') :=
  inferInstance
local instance (r' r'' : ℕ) :
    IsScalarTower R S (ic2 S XE' XO XD' r' ⊗[S] ic2 S XE'' XO XD'' r'') := inferInstance

omit [Module.Invertible R LE] [Module.Invertible S XE] in
/-- **`ic2Add` commutes with base change** (Deligne (9.7.9) over `S`): for `aS` compatible with
`a`, `ic2Add aS` is compatible with `ic2Add a` along `ic2BC` and
`(ic2BC' ⊗ ic2BC'') ⊗ pairLineBC`. -/
theorem compat_ic2Add (hO : IsBaseChange S αO) (hE : IsBaseChange S αE)
    (hE' : IsBaseChange S αE') (hE'' : IsBaseChange S αE'') (hD' : IsBaseChange S αD')
    (hD'' : IsBaseChange S αD'') {a : LE ≃ₗ[R] LE' ⊗[R] LE''}
    {aS : XE ≃ₗ[S] XE' ⊗[S] XE''} (ha : Compat αE (tensorMap (S := S) αE' αE'') a aS) :
    Compat (ic2BC hO hE αD (r' + r''))
      (tensorMap (S := S) (tensorMap (S := S) (ic2BC hO hE' αD' r') (ic2BC hO hE'' αD'' r''))
        (pairLineBC αO hD' hD'' αD))
      (ic2Add (LO := LO) (LD := LD) (LD' := LD') (LD'' := LD'') a)
      (ic2Add (LO := XO) (LD := XD) (LD' := XD') (LD'' := XD'') aS) := by
  unfold ic2Add
  have h1 := compat_arrowCongr (redBC_isBaseChange hO hE (r' + r''))
      (tensorMap_isBaseChange (redBC_isBaseChange hO hE' r') (redBC_isBaseChange hO hE'' r''))
      (compat_redAdd hO ha) (compat_detAdd (αD := αD) hO hD' hD'')
  have h2 := compat_homSplitP (αC := detBC hO αD') (αD := detBC hO αD'')
    (αP := pairLineBC αO hD' hD'' αD) (redBC_isBaseChange hO hE' r') (redBC_isBaseChange hO hE'' r'')
  exact fun x => (congrArg (homSplitP _ _ _ _ _) (h1 x)).trans (h2 _)

omit [Module.Invertible S XE] in
/-- **`ic2Add aS` is the base change of `ic2Add a`** (C's `isoBC`, unique by `compat_unique`). -/
theorem ic2Add_isoBC (hO : IsBaseChange S αO) (hE : IsBaseChange S αE)
    (hE' : IsBaseChange S αE') (hE'' : IsBaseChange S αE'') (hD : IsBaseChange S αD)
    (hD' : IsBaseChange S αD') (hD'' : IsBaseChange S αD'') {a : LE ≃ₗ[R] LE' ⊗[R] LE''}
    {aS : XE ≃ₗ[S] XE' ⊗[S] XE''} (ha : Compat αE (tensorMap (S := S) αE' αE'') a aS) :
    ic2Add (LO := XO) (LD := XD) (LD' := XD') (LD'' := XD'') (r' := r') (r'' := r'') aS =
      isoBC (ic2BC_isBaseChange hO hE hD (r' + r''))
        (tensorMap_isBaseChange (tensorMap_isBaseChange (ic2BC_isBaseChange hO hE' hD' r')
          (ic2BC_isBaseChange hO hE'' hD'' r'')) (pairLineBC_isBaseChange hO hD hD' hD''))
        (ic2Add (LO := LO) (LD := LD) (LD' := LD') (LD'' := LD'') a) :=
  compat_unique (ic2BC_isBaseChange hO hE hD (r' + r''))
    (compat_ic2Add hO hE hE' hE'' hD' hD'' ha) (isoBC_compat _ _ _)

end ArithCoh.Deligne.BC
