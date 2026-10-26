import FaltingsRRPointOriginalData36

/-! SOURCE ONLY / UNCOMPILED. The SAME original homogeneous κ/H, restricted
on the evaluation point's chart. The source point j and containing-chart
index t are independent. In particular Xi_j is never inverted at t.
No point resolution, comparison homotopy, or trace-selected class is chosen. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Projective ArithCoh.PNSerre
open scoped Classical TensorProduct
local macro "cross36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "T" => (cross36% originalPointAffineRing) C
local notation "N" => C.dimension
local notation "δ[" t "]" => (cross36% originalPointAffineDehom) C E σ t
local notation "P[" t "]" => (cross36% originalPointAffineSourceResolution) C E σ t
local notation "Q[" t "]" => (cross36% originalPointAffineCommonResolution) C E σ t
local notation "RC[" t "]" => (cross36% originalPointAffineConeResolution) C E σ t
local notation "r[" t "]" => (cross36% originalPointAffineRight) C E σ t
local notation "bP[" t "," n "]" => (cross36% originalPointAffineBaseChangedBasis) C E σ t n
local notation "bQ[" t "," n "]" => (cross36% originalPointAffineCommonBaseChangedBasis) C E σ t n

/-- Original point-j linear forms on the actual containing chart of t. -/
def originalPointCrossAffineEquations (j t : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Fin N → T :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  δ[t] ∘ (cross36% originalPointEquations) C E σ j

/-- The original κ column is only dehomogenized in the target chart. -/
def originalPointCrossAffineKappaColumn (j t : J) (n : ℕ)
    (a : Fin ((cross36% originalRank) C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm T N n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cross36% originalPointTermMap) δ[t] N n
    ((cross36% originalPointKappaColumn) C E σ j n a)

def originalPointCrossAffineHColumn (j t : J) (n : ℕ)
    (a : Fin ((cross36% originalCommonRank) C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    EquationTerm T N (n+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (cross36% originalPointTermMap) δ[t] N (n+1)
    ((cross36% originalPointCartierH) C E σ j n a)

private theorem crossKappaColumn_chain (j t : J) (n : ℕ)
    (a : Fin ((cross36% originalRank) C (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointCrossAffineEquations C E σ j t) n
      (originalPointCrossAffineKappaColumn C E σ j t (n+1) a) =
    ∑ b, δ[t] ((cross36% originalPointPolynomialMatrix) C σ n b a) •
      originalPointCrossAffineKappaColumn C E σ j t n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg ((cross36% originalPointTermMap) δ[t] N n)
    ((cross36% originalPointKappaColumn_chain) C E σ j n a)
  simpa only [originalPointCrossAffineEquations,originalPointCrossAffineKappaColumn,
    cross36% originalPointTermMap_differential,map_sum,
    cross36% originalPointTermMap_smul] using h

private theorem crossHColumn_succ (j t : J) (n : ℕ)
    (a : Fin ((cross36% originalCommonRank) C E (n+1))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    equationDifferential (originalPointCrossAffineEquations C E σ j t) (n+1)
      (originalPointCrossAffineHColumn C E σ j t (n+1) a) =
    (∑ b, δ[t] ((cross36% originalCommonRightPolynomial) C E σ (n+1) b a) •
      originalPointCrossAffineKappaColumn C E σ j t (n+1) b) -
    ∑ b, δ[t] ((cross36% originalCommonPolynomialMatrix) C E σ n b a) •
      originalPointCrossAffineHColumn C E σ j t n b := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := congrArg ((cross36% originalPointTermMap) δ[t] N (n+1))
    ((cross36% originalPointCartierH_succ) C E σ j n a)
  simpa only [originalPointCrossAffineEquations,originalPointCrossAffineKappaColumn,
    originalPointCrossAffineHColumn,cross36% originalPointTermMap_differential,
    map_sub,map_sum,cross36% originalPointTermMap_smul,
    cross36% originalPointCartierComposite] using h

/-- The source and common modules are precisely the original modules on t's
chart. There is no use of the source point's chart module at t. -/
def originalPointCrossAffineKappaTerm (j t : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    P[t].complex.X n ⟶ (equationChainComplex
      (originalPointCrossAffineEquations C E σ j t)).X n :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom (bP[t,n].constr T (originalPointCrossAffineKappaColumn C E σ j t n))

def originalPointCrossAffineH (j t : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Q[t].complex.X n ⟶ (equationChainComplex
      (originalPointCrossAffineEquations C E σ j t)).X (n+1) :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ModuleCat.ofHom (bQ[t,n].constr T (originalPointCrossAffineHColumn C E σ j t n))

private theorem crossKappaTerm_basis (j t : J) (n : ℕ)
    (a : Fin ((cross36% originalRank) C n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineKappaTerm C E σ j t n (bP[t,n] a) =
      originalPointCrossAffineKappaColumn C E σ j t n a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  bP[t,n].constr_basis _ _ a

private theorem crossH_basis (j t : J) (n : ℕ)
    (a : Fin ((cross36% originalCommonRank) C E n)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineH C E σ j t n (bQ[t,n] a) =
      originalPointCrossAffineHColumn C E σ j t n a :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  bQ[t,n].constr_basis _ _ a

private theorem crossKappaTerm_chain (j t : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineKappaTerm C E σ j t (n+1) ≫
      (equationChainComplex (originalPointCrossAffineEquations C E σ j t)).d (n+1) n =
    P[t].complex.d (n+1) n ≫ originalPointCrossAffineKappaTerm C E σ j t n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply bP[t,n+1].ext
  intro a
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,crossKappaTerm_basis,
    equationChainComplex_d]
  rw [crossKappaColumn_chain,cross36% originalPointAffineSourceDifferential_basis]
  simp only [map_sum,map_smul,crossKappaTerm_basis]
  simp_rw [cross36% originalPointAffineDehom_matrix]

private theorem crossH_zero (j t : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineH C E σ j t 0 ≫
      (equationChainComplex (originalPointCrossAffineEquations C E σ j t)).d 1 0 =
    r[t].f 0 ≫ originalPointCrossAffineKappaTerm C E σ j t 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply bQ[t,0].ext
  intro a
  have h := congrArg ((cross36% originalPointTermMap) δ[t] N 0)
    ((cross36% originalPointCartierH_zero) C E σ j a)
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,crossH_basis,
    cross36% originalPointAffineRight_basis,map_sum,map_smul,crossKappaTerm_basis,
    equationChainComplex_d]
  simpa only [originalPointCrossAffineEquations,originalPointCrossAffineKappaColumn,
    originalPointCrossAffineHColumn,cross36% originalPointTermMap_differential,
    cross36% originalPointCartierComposite,map_sum,
    cross36% originalPointTermMap_smul] using h

private theorem crossH_succ (j t : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineH C E σ j t (n+1) ≫
      (equationChainComplex (originalPointCrossAffineEquations C E σ j t)).d (n+2) (n+1) =
    r[t].f (n+1) ≫ originalPointCrossAffineKappaTerm C E σ j t (n+1) -
    Q[t].complex.d (n+1) n ≫ originalPointCrossAffineH C E σ j t n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply bQ[t,n+1].ext
  intro a
  simp only [ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sub,
    LinearMap.sub_apply,crossH_basis,cross36% originalPointAffineRight_basis,
    cross36% originalPointAffineCommonDifferential_basis,map_sum,map_smul,
    crossKappaTerm_basis,equationChainComplex_d]
  exact crossHColumn_succ C E σ j t n a

/-- Literal (κ,H) from the ORIGINAL target-chart raw Cartier cone. -/
def originalPointCrossAffineConeKappaTerm (j t : J) :
    (n : ℕ) → RC[t].complex.X n ⟶
      (equationChainComplex (originalPointCrossAffineEquations C E σ j t)).X n
  | 0 => originalPointCrossAffineKappaTerm C E σ j t 0
  | n+1 => ModuleCat.ofHom
      ((originalPointCrossAffineKappaTerm C E σ j t (n+1)).hom.comp
        (LinearMap.fst _ _ _) +
       (originalPointCrossAffineH C E σ j t n).hom.comp (LinearMap.snd _ _ _))

private theorem crossConeKappaTerm_chain (j t : J) (n : ℕ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineConeKappaTerm C E σ j t (n+1) ≫
      (equationChainComplex (originalPointCrossAffineEquations C E σ j t)).d (n+1) n =
    RC[t].complex.d (n+1) n ≫ originalPointCrossAffineConeKappaTerm C E σ j t n := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hk := congrArg (fun f => f x.1) (crossKappaTerm_chain C E σ j t n)
  cases n with
  | zero =>
    have hh := congrArg (fun f => f x.2) (crossH_zero C E σ j t)
    simpa only [cross36% originalPointAffineConeResolution,
      cross36% originalPointAffineConeComplex,ChainComplex.of_d,
      originalPointCrossAffineConeKappaTerm,cross36% originalPointAffineConeDifferential,
      ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.add_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,map_add] using congrArg₂ (·+·) hk hh
  | succ n =>
    have hh := congrArg (fun f => f x.2) (crossH_succ C E σ j t n)
    simp only [cross36% originalPointAffineConeResolution,
      cross36% originalPointAffineConeComplex,ChainComplex.of_d,
      originalPointCrossAffineConeKappaTerm,cross36% originalPointAffineConeDifferential,
      ModuleCat.hom_comp,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.prod_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,LinearMap.neg_apply,map_add,map_neg]
    rw [hk,hh]
    simp only [sub_eq_add_neg,add_assoc]

def originalPointCrossAffineConeKappa (j t : J) :
    RC[t].complex ⟶ equationChainComplex (originalPointCrossAffineEquations C E σ j t) where
  f := originalPointCrossAffineConeKappaTerm C E σ j t
  comm' n m _ := by
    by_cases h : n = m+1
    · subst n; exact crossConeKappaTerm_chain C E σ j t m
    · rw [HomologicalComplex.shape _ n m (by simpa [eq_comm] using h),
        HomologicalComplex.shape _ n m (by simpa [eq_comm] using h)]
      simp

/-- On the diagonal this is literally the retained original comparison. -/
theorem originalPointCrossAffineConeKappa_self (j : J) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointCrossAffineConeKappa C E σ j j =
      (cross36% originalPointAffineConeKappa) C E σ j :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rfl

end ArithCoh.Faltings.RRPointOriginalApplication
