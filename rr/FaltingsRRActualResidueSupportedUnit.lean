import FaltingsRRActualResidueNativeTraceProduct

/-! Canonical ORIGINAL supported pullback-unit H0,retaining its actual native
reference basis/lattice. Immediate FRR receiver: finite trace/norm for literal
original negative-Cartier insertion. Narrow checked e979 donor adaptation. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.DRR
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
attribute [local instance] RestrictScalars.moduleOrig

/-- SAME canonical pullback-unit map on literal original sections. -/
def actualHorizontalSupportedUnitSections :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf), ⊤) ≃ₗ[Γ(E.D, ⊤)]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤) :=
  (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤)
    Γ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf), ⊤)).trans
    ((appLinearEquiv (pullbackUnitIso E.ι) ⊤).trans
      (rsLinearEquiv (𝓞 K) Γ(E.D, ⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤)).symm)

/-- Original pullback(unitC) H0→actual unitE H0, through the SAME canonical
sheaf map; neither carrier nor native reference bases are identified by fiat. -/
def actualHorizontalSupportedUnitH0 :
    HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0 ≃ₗ[𝓞 K]
    HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0 :=
  (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf))).trans
    (((actualHorizontalSupportedUnitSections C E).restrictScalars (𝓞 K)).trans
      (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
        (SheafOfModules.unit E.D.ringCatSheaf)).symm)

/-- Exact original H0/section square for the actual unit carrier change. -/
theorem actualHorizontalSupportedUnitH0_sections
    (x : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0) :
    H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
      (SheafOfModules.unit E.D.ringCatSheaf) (actualHorizontalSupportedUnitH0 C E x) =
    actualHorizontalSupportedUnitSections C E
      (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
        ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) x) := by
  change (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    (SheafOfModules.unit E.D.ringCatSheaf))
    ((H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
      (SheafOfModules.unit E.D.ringCatSheaf)).symm _) = _
  exact (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl)
    (SheafOfModules.unit E.D.ringCatSheaf)).apply_symm_apply _

abbrev actualHorizontalSupportedUnitH0Carrier :=
  HR (baseHom (E.ι ≫ C.f))
    ((Scheme.Modules.pullback E.ι).obj (SheafOfModules.unit C.X.ringCatSheaf)) 0

/-- Canonical supported-unit generic map through actual pullbackUnitIso. -/
def actualHorizontalSupportedUnitH0GenericEquiv :
    (K ⊗[𝓞 K] actualHorizontalSupportedUnitH0Carrier C E) ≃ₗ[K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  (baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E)).trans
    (actualHorizontalUnitH0GenericEquiv C E)

/-- Exact canonical map on EVERY supported native tensor. -/
theorem actualHorizontalSupportedUnitH0GenericEquiv_tmul
    (a : K) (w : actualHorizontalSupportedUnitH0Carrier C E) :
    actualHorizontalSupportedUnitH0GenericEquiv C E (a ⊗ₜ[𝓞 K] w) =
      a ⊗ₜ[𝓞 K] actualHorizontalUnitH0SectionsEquiv C E
        (actualHorizontalSupportedUnitH0 C E w) := by
  change actualHorizontalUnitH0GenericEquiv C E
    (baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E) (a ⊗ₜ[𝓞 K] w)) = _
  rw [show baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E)
      (a ⊗ₜ[𝓞 K] w) = a ⊗ₜ[𝓞 K] actualHorizontalSupportedUnitH0 C E w by
    simp [baseChangeEquiv]]
  exact actualHorizontalUnitH0GenericEquiv_tmul C E a _

/-- Whole integral native lattice transport,not a basis equality. -/
theorem actualHorizontalSupportedUnitH0GenericEquiv_canLattice :
    (ArithCoh.DRR.canLattice (𝓞 K) K (actualHorizontalSupportedUnitH0Carrier C E)).map
      ((actualHorizontalSupportedUnitH0GenericEquiv C E).toLinearMap.restrictScalars (𝓞 K)) =
      (actualHorizontalTraceOrder C.toProjectiveFlatRelativeCurve E).toSubmodule := by
  rw [actualHorizontalSupportedUnitH0GenericEquiv,LinearEquiv.coe_trans,
    LinearMap.restrictScalars_comp,Submodule.map_comp]
  rw [ArithCoh.DRR.canLattice_map_baseChangeEquiv,actualHorizontalUnitH0GenericEquiv_canLattice]

/-- Literal original negative-Cartier supported-unit determinant recipe. -/
def actualHorizontalSupportedUnitH0DetData :
    IntegralDeterminantData (𝓞 K) K (actualHorizontalSupportedUnitH0Carrier C E) :=
  curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (SheafOfModules.unit C.X.ringCatSheaf)
    (fun _ => ⟨⊤,trivial,⟨Scheme.Modules.restrictUnitIso (⊤ : C.X.Opens).ι⟩⟩)

/-- Computed determinant of the CANONICAL unit carrier change in its SAME
native reference bases. The index equivalence is produced,not assumed. -/
def actualHorizontalSupportedUnitDetScalar : K :=
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let c := (actualHorizontalUnitH0DetData C E).basis
  determinantScalar b (c.reindex (c.indexEquiv (b.map (baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E)))))
    (baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E))

/-- EXACT native determinant-lattice normalization of canonical unit transport;
no silent unit-carrier or reference-basis equality. -/
theorem actualHorizontalSupportedUnitDetScalar_product :
    Submodule.span (𝓞 K) {actualHorizontalSupportedUnitDetScalar C E} *
      ((actualHorizontalSupportedUnitH0DetData C E).lattice : Submodule (𝓞 K) K) =
      ((actualHorizontalUnitH0DetData C E).lattice : Submodule (𝓞 K) K) := by
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let c := (actualHorizontalUnitH0DetData C E).basis
  have h := detIdeal_map_normalized b (c.reindex (c.indexEquiv (b.map (baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E)))))
    (baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E))
    (canLattice (𝓞 K) K (actualHorizontalSupportedUnitH0Carrier C E))
  rw [canLattice_map_baseChangeEquiv,detIdeal_reindex] at h
  change detIdeal (actualHorizontalUnitH0DetData C E).basis
    (canLattice (𝓞 K) K (actualHorizontalUnitH0 C E)) =
      Submodule.span (𝓞 K) {actualHorizontalSupportedUnitDetScalar C E} *
        detIdeal (actualHorizontalSupportedUnitH0DetData C E).basis
          (canLattice (𝓞 K) K (actualHorizontalSupportedUnitH0Carrier C E)) at h
  rw [← (actualHorizontalUnitH0DetData C E).lattice_eq,
    ← (actualHorizontalSupportedUnitH0DetData C E).lattice_eq] at h
  exact h.symm

/-- Canonical determinant transport scalar is produced and nonzero. -/
theorem actualHorizontalSupportedUnitDetScalar_ne_zero :
    actualHorizontalSupportedUnitDetScalar C E ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- Existing normalized determinant map on the LITERAL original supported
unit native line,not an unspecified isomorphism of ideal classes. -/
def actualHorizontalSupportedUnitDetEquiv :
    ((actualHorizontalSupportedUnitH0DetData C E).lattice : Submodule (𝓞 K) K) ≃ₗ[𝓞 K]
      ((actualHorizontalUnitH0DetData C E).lattice : Submodule (𝓞 K) K) := by
  let b := (actualHorizontalSupportedUnitH0DetData C E).basis
  let c := (actualHorizontalUnitH0DetData C E).basis
  let e := baseChangeEquiv (K := K) (actualHorizontalSupportedUnitH0 C E)
  let c' := c.reindex (c.indexEquiv (b.map e))
  let d := integralDeterminantEquiv b c' e
    (canLattice (𝓞 K) K (actualHorizontalSupportedUnitH0Carrier C E))
    (canLattice (𝓞 K) K (actualHorizontalUnitH0 C E))
    (canLattice_map_baseChangeEquiv (actualHorizontalSupportedUnitH0 C E))
  exact (LinearEquiv.ofEq _ _ (actualHorizontalSupportedUnitH0DetData C E).lattice_eq).trans
    (d.trans (LinearEquiv.ofEq _ _ (by
      dsimp only [c']
      rw [detIdeal_reindex]
      exact (actualHorizontalUnitH0DetData C E).lattice_eq.symm)))

/-- Whole canonical native determinant transport is the COMPUTED scalar map. -/
theorem actualHorizontalSupportedUnitDetEquiv_apply
    (x : ((actualHorizontalSupportedUnitH0DetData C E).lattice : Submodule (𝓞 K) K)) :
    (actualHorizontalSupportedUnitDetEquiv C E x : K) =
      actualHorizontalSupportedUnitDetScalar C E * x := rfl

end ArithCoh.Faltings.RiemannRochConstruction
