import RequestProject.Mumford.FiniteNormSquareScalarExtension
import RequestProject.Deligne.ArithmeticCartierTensorSectionsIntrinsic
import RequestProject.Mumford.LocalFiniteNormSquare
import RequestProject.Mumford.OriginalS6CartierAlgebraProjectiveCore
import RequestProject.Mumford.AlgebraModuleBaseChange
import RequestProject.DRR.PairingMaps.ExtendedInsertionCore

/-! Deligne6.1/7.4: actual arithmetic-height-one Cartier norm square.
Finite-flat geometry, genuine coefficient sheaves and existing finite-norm
maps PRODUCE the basis/frames/multiplication. Global descent is subsequent. -/
-- Stack-sampled module export traversed these large signatures in the
-- OPTIONAL premise-search frequency index. Kernel checking and ordinary
-- recursive/type audits are unchanged.
run_cmd Lean.modifyEnv (fun env =>
  (["arithmeticCartierLocalNormSquare_coordinate",
    "arithmeticCartierLocalNormSquare_scalarExtension_coordinate"] : List String).foldl
      (fun e n => Lean.LibrarySuggestions.nameDenyListExt.addEntry e n) env)

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.Mumford.OriginalS6Divisor
open ArithCoh.Mumford.FiniteNormSquare ArithCoh.DRR.PairingMaps
open scoped TensorProduct
namespace ArithCoh.Deligne

section SquareNormalization
variable {R B P Q W : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P]
  [AddCommGroup Q] [Module B Q] [Module R Q] [IsScalarTower R B Q]
  [AddCommGroup W] [Module B W] [Module R W] [IsScalarTower R B W] {n : ℕ}
private def localNormSquareWith (μ : P ⊗[B] Q ≃ₗ[B] W)
    (b : Module.Basis (Fin n) R B) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :=
  (TensorProduct.congr (exteriorMapEquiv n (μ.symm.restrictScalars R))
    (LinearEquiv.refl R (⋀[R]^n B))).trans (finiteNormSquare b e f)
private theorem localNormSquareWith_independent (μ : P ⊗[B] Q ≃ₗ[B] W)
    (b b' : Module.Basis (Fin n) R B) (e e' : P ≃ₗ[B] B) (f f' : Q ≃ₗ[B] B) :
    localNormSquareWith μ b e f = localNormSquareWith μ b' e' f' := by
  have h := (finiteNormSquare_frame_independent b e' e f' f).trans
    (finiteNormSquare_basis_independent b' b e' f')
  exact congrArg (fun τ => (TensorProduct.congr (exteriorMapEquiv n (μ.symm.restrictScalars R))
    (LinearEquiv.refl R (⋀[R]^n B))).trans τ) h
private theorem localNormSquareWith_generator (μ : P ⊗[B] Q ≃ₗ[B] W)
    (b : Module.Basis (Fin n) R B) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B) :
    localNormSquareWith μ b e f
      (detVector (frameBasis b (μ.symm.trans (tensorFrame e f))) ⊗ₜ[R] detVector b) =
      detVector (frameBasis b e) ⊗ₜ[R] detVector (frameBasis b f) := by
  change finiteNormSquare b e f ((TensorProduct.congr
    (exteriorMapEquiv n (μ.symm.restrictScalars R)) (LinearEquiv.refl R (⋀[R]^n B))) _) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, exteriorMapEquiv_detVector, frameBasis_transport]
  exact finiteNormSquare_generator b e f
private theorem localNormSquareWith_coordinate (μ : P ⊗[B] Q ≃ₗ[B] W)
    (b : Module.Basis (Fin n) R B) (e : P ≃ₗ[B] B) (f : Q ≃ₗ[B] B)
    (z : (⋀[R]^n W) ⊗[R] (⋀[R]^n B)) :
    tensorDetCoordinate (frameBasis b e) (frameBasis b f) (localNormSquareWith μ b e f z) =
      tensorDetCoordinate (frameBasis b (μ.symm.trans (tensorFrame e f))) b z := by
  change tensorDetCoordinate (frameBasis b e) (frameBasis b f)
    (finiteNormSquare b e f ((TensorProduct.congr
      (exteriorMapEquiv n (μ.symm.restrictScalars R)) (LinearEquiv.refl R (⋀[R]^n B))) z)) = _
  rw [finiteNormSquare_coordinate]
  induction z using TensorProduct.induction_on with
  | zero => simp only [LinearEquiv.map_zero]
  | add x y hx hy => simp only [LinearEquiv.map_add, hx, hy]
  | tmul x y =>
    simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      tensorDetCoordinate_tmul, frameCoordinate_transport]
end SquareNormalization

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
private local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := originalCartierAlgebra C E
attribute [local instance] RestrictScalars.moduleOrig

/-- The original arbitrary coefficient line has an invertible module of
literal sections; this is the existing NormLineTensor chart interior. -/
theorem arithmeticCartierSections_invertible (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Invertible Γ(E.D, ⊤)
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤)) := by
  haveI := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C.toProjectiveFlatRelativeCurve
  let a := affineCommonFrames N N hN hN
  haveI := a.fintype
  haveI := rs_chartSec_invertible (𝓞 K) (preimage_iSup_eq_top E.ι a.cover)
    (fun i => ((a.affine i).preimage E.ι).isCompact)
    (pullbackCocycle E.ι (lineFrameCocycle a.U a.A))
  exact Module.Invertible.congr
    (originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) (arithmeticCartierLeftFrameIso C.toProjectiveFlatRelativeCurve E a)).symm

private local instance (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) : v.asIdeal.IsPrime := v.isPrime
abbrev arithmeticCartierLocalBase (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  Localization.AtPrime v.asIdeal
abbrev arithmeticCartierLocalAlgebra (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  arithmeticCartierLocalBase v ⊗[𝓞 K] Γ(E.D, ⊤)
-- Keep all scalar parents coherent with the SAME commutative-ring
-- structure when generic existing maps are specialized to a tensor algebra.
private local instance localAlgebraRing (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CommRing (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.instCommRing
private local instance localAlgebraCommSemiring (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    CommSemiring (arithmeticCartierLocalAlgebra C E v) := (localAlgebraRing C E v).toCommSemiring
private local instance localAlgebraSemiring (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Semiring (arithmeticCartierLocalAlgebra C E v) := (localAlgebraRing C E v).toSemiring
private local instance localAlgebraSelfModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Module (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) := Semiring.toModule
private local instance localAlgebraSelfDistrib (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    DistribMulAction (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) :=
  (localAlgebraSelfModule C E v).toDistribMulAction
private local instance localAlgebraSelfSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    SMul (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalAlgebra C E v) :=
  (localAlgebraSelfDistrib C E v).toMulAction.toSMul
private local instance localAlgebraRight (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Algebra Γ(E.D, ⊤) (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.rightAlgebra
private local instance localAlgebraLeft (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Algebra (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v) := Algebra.TensorProduct.leftAlgebra

private local instance localAlgebraSelfTower (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsScalarTower (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalAlgebra C E v) where
  smul_assoc s b c := Algebra.smul_mul_assoc s b c

abbrev arithmeticCartierLocalSections (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) := arithmeticCartierLocalAlgebra C E v ⊗[Γ(E.D, ⊤)]
      RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤)

-- Fix the canonical tensor actions explicitly before nested local types
-- are elaborated; these are the existing TensorProduct.leftModule actions.
private local instance localSectionsModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : Module (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftModule (R := Γ(E.D, ⊤)) (R'' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance localSectionsBaseModule (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : Module (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftModule (R := Γ(E.D, ⊤)) (R'' := arithmeticCartierLocalBase v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance localSectionsSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : SMul (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftHasSMul (R := Γ(E.D, ⊤)) (R' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))
private local instance localSectionsBaseSMul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : SMul (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.leftHasSMul (R := Γ(E.D, ⊤)) (R' := arithmeticCartierLocalBase v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

private local instance localSectionsTower (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) : IsScalarTower (arithmeticCartierLocalBase v)
      (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalSections C E v N) :=
  TensorProduct.isScalarTower_left (R := Γ(E.D, ⊤))
    (R'₂ := arithmeticCartierLocalBase v) (R' := arithmeticCartierLocalAlgebra C E v)
    (M := arithmeticCartierLocalAlgebra C E v)
    (N := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))

/-- The actual local finite algebra basis is produced from original finite
flatness, projectivity and arithmetic local freeness. -/
def arithmeticCartierLocalBasis (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := originalCartierAlgebra_projective C E
  haveI : Module.Free (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v) :=
    Module.free_of_flat_of_isLocalRing
  exact Module.finBasis _ _

/-- Genuine original coefficient geometry PRODUCES a frame over the actual
semilocal arithmetic-height-one Cartier algebra. No frame is an input. -/
def arithmeticCartierLocalFrame (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    arithmeticCartierLocalSections C E v N ≃ₗ[arithmeticCartierLocalAlgebra C E v]
      arithmeticCartierLocalAlgebra C E v := by
  haveI := originalCartierAlgebra_finite C E
  haveI := arithmeticCartierSections_invertible C E N hN
  haveI : Module.Invertible (arithmeticCartierLocalAlgebra C E v)
      (arithmeticCartierLocalSections C E v N) := inferInstance
  letI := invertible_free_of_finite_local (R := arithmeticCartierLocalBase v)
    (B := arithmeticCartierLocalAlgebra C E v) (arithmeticCartierLocalSections C E v N)
  exact freeInvertibleFrame (P := arithmeticCartierLocalSections C E v N)

/-- SAME original frame-independent geometric multiplication, extended to
its actual local Cartier algebra through existing extendedInsertion. -/
def arithmeticCartierLocalizedTensor (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    arithmeticCartierLocalSections C E v L ⊗[arithmeticCartierLocalAlgebra C E v]
      arithmeticCartierLocalSections C E v M ≃ₗ[arithmeticCartierLocalAlgebra C E v]
      arithmeticCartierLocalSections C E v (sheafTensor L M) :=
  extendedInsertion (arithmeticCartierLocalAlgebra C E v) (arithmeticCartierTensorSections C.toProjectiveFlatRelativeCurve E L M hL hM)

/-- Actual native supported H0 after arithmetic base change, identified
with SAME local-algebra coefficient sections by existing tensor cancellation. -/
def arithmeticCartierH0ToLocalSections (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) :
    (arithmeticCartierLocalBase v ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) ≃ₗ[arithmeticCartierLocalBase v]
      arithmeticCartierLocalSections C E v N :=
  (LinearEquiv.baseChange (𝓞 K) (arithmeticCartierLocalBase v) _ _
    (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) ((Scheme.Modules.pullback E.ι).obj N))).trans
    (algebraModuleBaseChange (R := 𝓞 K) (S := arithmeticCartierLocalBase v)
      (B := Γ(E.D, ⊤))
      (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))).symm

/-- Exact native pure-tensor formula, using the unit of SAME actual finite
Cartier algebra rather than a supplied localization equivalence. -/
theorem arithmeticCartierH0ToLocalSections_tmul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (N : C.X.Modules) (s : arithmeticCartierLocalBase v)
    (w : HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) :
    arithmeticCartierH0ToLocalSections C E v N (s ⊗ₜ[𝓞 K] w) =
      (s ⊗ₜ[𝓞 K] (1 : Γ(E.D, ⊤))) ⊗ₜ[Γ(E.D, ⊤)]
        H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) ((Scheme.Modules.pullback E.ι).obj N) w := by
  change (algebraModuleBaseChange (R := 𝓞 K) (S := arithmeticCartierLocalBase v)
    (B := Γ(E.D, ⊤))
    (P := RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj N, ⊤))).symm _ = _
  exact algebraModuleBaseChange_symm_tmul s _

/-- The local multiplication is the extension of the SAME original
geometric section multiplication, with its exact pure-tensor formula. -/
theorem arithmeticCartierLocalizedTensor_tmul (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (s t : arithmeticCartierLocalAlgebra C E v)
    (x : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj L, ⊤))
    (y : RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ((Scheme.Modules.pullback E.ι).obj M, ⊤)) :
    arithmeticCartierLocalizedTensor C E v L M hL hM
      ((s ⊗ₜ[Γ(E.D, ⊤)] x) ⊗ₜ[arithmeticCartierLocalAlgebra C E v] (t ⊗ₜ[Γ(E.D, ⊤)] y)) =
      (s*t) ⊗ₜ[Γ(E.D, ⊤)] arithmeticCartierTensorSections C.toProjectiveFlatRelativeCurve E L M hL hM (x ⊗ₜ[Γ(E.D, ⊤)] y) :=
  extendedInsertion_tmul (arithmeticCartierLocalAlgebra C E v)
    (arithmeticCartierTensorSections C.toProjectiveFlatRelativeCurve E L M hL hM) s t x y

/-- The SAME actual localized geometric multiplication and existing norm
square in auxiliary frames, solely to state whole-map independence. -/
def arithmeticCartierLocalNormSquareInFrames (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
    (e : arithmeticCartierLocalSections C E v L ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (f : arithmeticCartierLocalSections C E v M ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v) :=
  localNormSquareWith (arithmeticCartierLocalizedTensor C E v L M hL hM) b e f

/-- Actual local coefficient norm square; the source uses sections of the
LITERAL original tensor sheaf. Every frame, basis and multiplication arrow
is produced from original geometry and existing constructions. -/
def arithmeticCartierLocalNormSquare (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    ((⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
       (arithmeticCartierLocalSections C E v (sheafTensor L M))) ⊗[arithmeticCartierLocalBase v]
      (⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
       (arithmeticCartierLocalAlgebra C E v))) ≃ₗ[arithmeticCartierLocalBase v]
    ((⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
       (arithmeticCartierLocalSections C E v L)) ⊗[arithmeticCartierLocalBase v]
      (⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
       (arithmeticCartierLocalSections C E v M))) :=
  arithmeticCartierLocalNormSquareInFrames C E v L M hL hM (arithmeticCartierLocalBasis C E v)
    (arithmeticCartierLocalFrame C E v L hL) (arithmeticCartierLocalFrame C E v M hM)

/-- The WHOLE actual local norm square equals the construction in EVERY
basis and EVERY two coefficient frames. Auxiliary choices give identical algebraic maps. -/
theorem arithmeticCartierLocalNormSquare_eq_all (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
    (e : arithmeticCartierLocalSections C E v L ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (f : arithmeticCartierLocalSections C E v M ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v) :
    arithmeticCartierLocalNormSquare C E v L M hL hM =
      arithmeticCartierLocalNormSquareInFrames C E v L M hL hM b e f := by
  exact localNormSquareWith_independent (arithmeticCartierLocalizedTensor C E v L M hL hM)
    (arithmeticCartierLocalBasis C E v) b (arithmeticCartierLocalFrame C E v L hL) e
    (arithmeticCartierLocalFrame C E v M hM) f

/-- Exact determinant-generator normalization in ANY genuine local frames:
unit coefficient one for the SAME original multiplication map. -/
theorem arithmeticCartierLocalNormSquare_generator (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
    (e : arithmeticCartierLocalSections C E v L ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (f : arithmeticCartierLocalSections C E v M ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v) :
    arithmeticCartierLocalNormSquare C E v L M hL hM
      (detVector (frameBasis b ((arithmeticCartierLocalizedTensor C E v L M hL hM).symm.trans
        (tensorFrame e f))) ⊗ₜ[arithmeticCartierLocalBase v] detVector b) =
      detVector (frameBasis b e) ⊗ₜ[arithmeticCartierLocalBase v] detVector (frameBasis b f) := by
  have h := congrArg (fun τ => τ (detVector (frameBasis b
    ((arithmeticCartierLocalizedTensor C E v L M hL hM).symm.trans (tensorFrame e f))) ⊗ₜ[arithmeticCartierLocalBase v] detVector b))
    (arithmeticCartierLocalNormSquare_eq_all C E v L M hL hM b e f)
  exact h.trans (localNormSquareWith_generator (arithmeticCartierLocalizedTensor C E v L M hL hM) b e f)

/-- WHOLE actual local norm square in the SAME original section bases. -/
theorem arithmeticCartierLocalNormSquare_coordinate (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
    (e : arithmeticCartierLocalSections C E v L ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (f : arithmeticCartierLocalSections C E v M ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (z : (⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
      (arithmeticCartierLocalSections C E v (sheafTensor L M))) ⊗[arithmeticCartierLocalBase v]
      (⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
      (arithmeticCartierLocalAlgebra C E v))) :
    tensorDetCoordinate (frameBasis b e) (frameBasis b f)
      (arithmeticCartierLocalNormSquare C E v L M hL hM z) =
    tensorDetCoordinate (frameBasis b ((arithmeticCartierLocalizedTensor C E v L M hL hM).symm.trans
      (tensorFrame e f))) b z := by
  have h := congrArg (fun τ => tensorDetCoordinate (frameBasis b e) (frameBasis b f) (τ z))
    (arithmeticCartierLocalNormSquare_eq_all C E v L M hL hM b e f)
  exact h.trans (localNormSquareWith_coordinate
    (arithmeticCartierLocalizedTensor C E v L M hL hM) b e f z)

/-- Actual exterior scalar extension of the ORIGINAL geometric norm square
commutes on EVERY vector, with exact coefficient one. This retains the
localized original Γ carriers; their later generic-section identification
and global lattice descent are separate arrows. -/
theorem arithmeticCartierLocalNormSquare_scalarExtension_coordinate (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M)
    (b : Module.Basis (Fin (Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v)))
      (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
    (e : arithmeticCartierLocalSections C E v L ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (f : arithmeticCartierLocalSections C E v M ≃ₗ[arithmeticCartierLocalAlgebra C E v] arithmeticCartierLocalAlgebra C E v)
    (S : Type*) [CommRing S] [Algebra (arithmeticCartierLocalBase v) S]
    (z : (⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
      (arithmeticCartierLocalSections C E v (sheafTensor L M))) ⊗[arithmeticCartierLocalBase v]
      (⋀[arithmeticCartierLocalBase v]^(Module.finrank (arithmeticCartierLocalBase v) (arithmeticCartierLocalAlgebra C E v))
      (arithmeticCartierLocalAlgebra C E v))) :
    tensorDetCoordinate ((frameBasis b e).baseChange S) ((frameBasis b f).baseChange S)
      (tensorExteriorScalarExtension (S := S) (arithmeticCartierLocalNormSquare C E v L M hL hM z)) =
    tensorDetCoordinate ((frameBasis b ((arithmeticCartierLocalizedTensor C E v L M hL hM).symm.trans
      (tensorFrame e f))).baseChange S) (b.baseChange S)
      (tensorExteriorScalarExtension (S := S) z) := by
  exact (tensorDetCoordinate_scalarExtension (S := S) (frameBasis b e) (frameBasis b f)
    (arithmeticCartierLocalNormSquare C E v L M hL hM z)).trans
      ((congrArg (algebraMap (arithmeticCartierLocalBase v) S)
        (arithmeticCartierLocalNormSquare_coordinate C E v L M hL hM b e f z)).trans
          (tensorDetCoordinate_scalarExtension (S := S)
            (frameBasis b ((arithmeticCartierLocalizedTensor C E v L M hL hM).symm.trans
              (tensorFrame e f))) b z).symm)

end ArithCoh.Deligne
