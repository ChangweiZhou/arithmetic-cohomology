import RequestProject.Mumford.UniversalWeierstrass.SchemeModel
import RequestProject.Infrastructure.AdjoinRootPres
import RequestProject.Infrastructure.CotangentLocalization
import RequestProject.Infrastructure.CotangentDetMap
import RequestProject.Infrastructure.DetCompute

/-!
# `ω = det T^∨` for the Weierstrass family, and its trivialisation (I1)

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §11 and the committed receipt.

`ω_{E_W/S}` is constructed chart by chart as the presentation-independent determinant of the
naive cotangent complex, `cotangentDetLine`, from `RequestProject/Infrastructure/`:
* `D₊(Z) = Spec k[y][x]/(F)` and `D₊(Y) = Spec k[z][x']/(G)` carry the hypersurface
  presentations `PZ W`, `PY W`, in two variables;
* their localisations `Zloc W`, `Yloc W` present the overlap `D₊(Y) ∩ D₊(Z)`;
* `locIso` identifies `Ov ⊗ ω_Z` and `Ov ⊗ ω_Y` with `cotangentDetLine (Zloc W)` and
  `cotangentDetLine (Yloc W)`;
* the transition between these is the canonical isomorphism `canonicalIso (Yloc W) (Zloc W)`.

It is computed (`canonicalIso_map`) by the substitution `φ : (T', x', z) ↦ (y, xT, T)`.
-/

noncomputable section

open Polynomial ArithCoh.Infrastructure Module TensorProduct

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The chart presentations -/

/-- The presentation `k[x, y] → O(D₊Z)`. -/
abbrev PZ : Algebra.Generators k (ZRing W) (Option Unit) := adjoinRootPres (zPoly W)
/-- The presentation `k[x', z] → O(D₊Y)`. -/
abbrev PY : Algebra.Generators k (YRing W) (Option Unit) := adjoinRootPres (yPoly W)

/-- The two-variable Weierstrass equation `F(x, y)`. -/
def Fmv : MvPolynomial (Option Unit) k :=
  MvPolynomial.X none ^ 3 + MvPolynomial.C W.a₂ * MvPolynomial.X none ^ 2 +
    (MvPolynomial.C W.a₄ - MvPolynomial.C W.a₁ * MvPolynomial.X (some ())) *
      MvPolynomial.X none +
    (MvPolynomial.C W.a₆ - MvPolynomial.X (some ()) ^ 2 -
      MvPolynomial.C W.a₃ * MvPolynomial.X (some ()))

/-- The two-variable equation at infinity `G(x', z)`. -/
def Gmv : MvPolynomial (Option Unit) k :=
  MvPolynomial.X none ^ 3 + MvPolynomial.C W.a₂ * MvPolynomial.X (some ()) *
      MvPolynomial.X none ^ 2 +
    (MvPolynomial.C W.a₄ * MvPolynomial.X (some ()) ^ 2 -
      MvPolynomial.C W.a₁ * MvPolynomial.X (some ())) * MvPolynomial.X none +
    (MvPolynomial.C W.a₆ * MvPolynomial.X (some ()) ^ 3 -
      MvPolynomial.C W.a₃ * MvPolynomial.X (some ()) ^ 2 -
      MvPolynomial.X (some ()))

lemma eqnMv_zPoly : eqnMv (zPoly W) = Fmv W := by
  apply (twoVarEquiv (R := k)).injective
  rw [eqnMv, AlgEquiv.apply_symm_apply, Fmv]
  simp [zPoly, map_add, map_mul, map_sub, map_pow]

lemma eqnMv_yPoly : eqnMv (yPoly W) = Gmv W := by
  apply (twoVarEquiv (R := k)).injective
  rw [eqnMv, AlgEquiv.apply_symm_apply, Gmv]
  simp [yPoly, map_add, map_mul, map_sub, map_pow]

/-! ### The overlap as a localisation of both charts -/

/-- `O(D₊Z) → O(Ov)`. -/
instance algZ : Algebra (ZRing W) (OvRing W) := (resZ W).toRingHom.toAlgebra
/-- `O(D₊Y) → O(Ov)`. -/
instance algY : Algebra (YRing W) (OvRing W) := (resY W).toRingHom.toAlgebra

instance towerZ : IsScalarTower k (ZRing W) (OvRing W) :=
  IsScalarTower.of_algebraMap_eq fun c => ((resZ W).commutes c).symm
instance towerY : IsScalarTower k (YRing W) (OvRing W) :=
  IsScalarTower.of_algebraMap_eq fun c => ((resY W).commutes c).symm

/-- `y ∈ O(D₊Z)`. -/
abbrev yZ : ZRing W := AdjoinRoot.of (zPoly W) X
/-- `z ∈ O(D₊Y)`. -/
abbrev zY : YRing W := AdjoinRoot.of (yPoly W) X

instance locZ : IsLocalization.Away (yZ W) (OvRing W) := ovRing_isLocalization W
instance locY : IsLocalization.Away (zY W) (OvRing W) := ovRing_isLocalizationY W

lemma algebraMap_yZ : algebraMap (ZRing W) (OvRing W) (yZ W) = ovY W 1 := by
  change resZ W _ = _
  rw [resZ_of, zBase_X]

lemma algebraMap_zY : algebraMap (YRing W) (OvRing W) (zY W) = ovY W (-1) := by
  change resY W _ = _
  rw [resY_of, yBase, coe_eval₂RingHom, eval₂_X]

lemma invSelf_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (r : R)
    [IsLocalization.Away r A] (u : A) (hu : algebraMap R A r * u = 1) :
    IsLocalization.Away.invSelf (S := A) r = u := by
  calc IsLocalization.Away.invSelf (S := A) r
      = IsLocalization.Away.invSelf (S := A) r * (algebraMap R A r * u) := by rw [hu, mul_one]
    _ = (algebraMap R A r * IsLocalization.Away.invSelf (S := A) r) * u := by ring
    _ = u := by rw [IsLocalization.Away.mul_invSelf, one_mul]

lemma invSelf_yZ : IsLocalization.Away.invSelf (S := OvRing W) (yZ W) = ovY W (-1) :=
  invSelf_eq _ _ (by rw [algebraMap_yZ, ovY_mul_neg])

lemma invSelf_zY : IsLocalization.Away.invSelf (S := OvRing W) (zY W) = ovY W 1 :=
  invSelf_eq _ _ (by rw [algebraMap_zY, ← ovY_add, neg_add_cancel, ovY_zero])

/-! ### The localised presentations of the overlap -/

/-- `k[T, x, y] → O(Ov)`, `T ↦ 1/y`. -/
abbrev Zloc : Algebra.Generators k (OvRing W) (Unit ⊕ Option Unit) :=
  locPres (OvRing W) (yZ W) (PZ W)
/-- `k[T', x', z] → O(Ov)`, `T' ↦ 1/z`. -/
abbrev Yloc : Algebra.Generators k (OvRing W) (Unit ⊕ Option Unit) :=
  locPres (OvRing W) (zY W) (PY W)

lemma Zloc_val_inl : (Zloc W).val (Sum.inl ()) = ovY W (-1) := by
  rw [Algebra.Generators.comp_val, Sum.elim_inl, Algebra.Generators.localizationAway_val,
    invSelf_yZ]
lemma Zloc_val_x : (Zloc W).val (Sum.inr none) = AdjoinRoot.root (ovPoly W) := by
  rw [Algebra.Generators.comp_val, Sum.elim_inr]
  change resZ W (AdjoinRoot.root _) = _
  rw [resZ_root]
lemma Zloc_val_y : (Zloc W).val (Sum.inr (some ())) = ovY W 1 := by
  rw [Algebra.Generators.comp_val, Sum.elim_inr]
  exact algebraMap_yZ W

lemma Yloc_val_inl : (Yloc W).val (Sum.inl ()) = ovY W 1 := by
  rw [Algebra.Generators.comp_val, Sum.elim_inl, Algebra.Generators.localizationAway_val,
    invSelf_zY]
lemma Yloc_val_x : (Yloc W).val (Sum.inr none) = AdjoinRoot.root (ovPoly W) * ovY W (-1) := by
  rw [Algebra.Generators.comp_val, Sum.elim_inr]
  change resY W (AdjoinRoot.root _) = _
  rw [resY_root]
lemma Yloc_val_z : (Yloc W).val (Sum.inr (some ())) = ovY W (-1) := by
  rw [Algebra.Generators.comp_val, Sum.elim_inr]
  exact algebraMap_zY W

/-! ### The substitution `φ : (T', x', z) ↦ (y, xT, T)` -/

/-- The values of `φ` on the variables of `Yloc`. -/
def φval : Unit ⊕ Option Unit → (Zloc W).Ring
  | Sum.inl _ => MvPolynomial.X (Sum.inr (some ()))
  | Sum.inr none => MvPolynomial.X (Sum.inr none) * MvPolynomial.X (Sum.inl ())
  | Sum.inr (some _) => MvPolynomial.X (Sum.inl ())

/-- **The morphism of presentations** `Yloc → Zloc`. -/
def φhom : (Yloc W).Hom (Zloc W) where
  val := φval W
  aeval_val t := by
    rcases t with u | _ | ⟨⟨⟩⟩
    · obtain rfl : u = () := rfl
      simp only [φval, MvPolynomial.aeval_X, Zloc_val_y, Yloc_val_inl, Algebra.algebraMap_self,
        RingHom.id_apply]
    · simp only [φval, map_mul, MvPolynomial.aeval_X, Zloc_val_x, Zloc_val_inl, Yloc_val_x,
        Algebra.algebraMap_self, RingHom.id_apply]
    · simp only [φval, MvPolynomial.aeval_X, Zloc_val_inl, Yloc_val_z, Algebra.algebraMap_self,
        RingHom.id_apply]

/-! ### Bases and the chart generators of `ω` -/

instance freeZ : Module.Free (ZRing W) (PZ W).toExtension.Cotangent :=
  .of_basis (adjoinRootPresBasis (zPoly W) (zPoly_monic W))
instance finiteZ : Module.Finite (ZRing W) (PZ W).toExtension.Cotangent :=
  .of_basis (adjoinRootPresBasis (zPoly W) (zPoly_monic W))
instance freeY : Module.Free (YRing W) (PY W).toExtension.Cotangent :=
  .of_basis (adjoinRootPresBasis (yPoly W) (yPoly_monic W))
instance finiteY : Module.Finite (YRing W) (PY W).toExtension.Cotangent :=
  .of_basis (adjoinRootPresBasis (yPoly W) (yPoly_monic W))

/-- `Option Unit ≃ Fin 2`, `none ↦ 0` (the fibre variable `x`), `some ↦ 1` (the base variable). -/
def optFin : Option Unit ≃ Fin 2 where
  toFun o := o.elim 0 (fun _ => 1)
  invFun i := if i = 0 then none else some ()
  left_inv o := by rcases o with _ | ⟨⟨⟩⟩ <;> simp
  right_inv i := by fin_cases i <;> simp

instance nontrivialZ : Nontrivial (ZRing W) := ⟨⟨zBasis W (0, 0), 0, (zBasis W).ne_zero _⟩⟩
instance nontrivialY : Nontrivial (YRing W) := ⟨⟨yBasis W (0, 0), 0, (yBasis W).ne_zero _⟩⟩
instance nontrivialOv : Nontrivial (OvRing W) := ⟨⟨ovBasis W (0, 0), 0, (ovBasis W).ne_zero _⟩⟩

lemma finrank_cotZ : Module.finrank (ZRing W) (PZ W).toExtension.Cotangent = 1 := by
  rw [Module.finrank_eq_card_basis (adjoinRootPresBasis (zPoly W) (zPoly_monic W)),
    Fintype.card_fin]
lemma finrank_cotY : Module.finrank (YRing W) (PY W).toExtension.Cotangent = 1 := by
  rw [Module.finrank_eq_card_basis (adjoinRootPresBasis (yPoly W) (yPoly_monic W)),
    Fintype.card_fin]
lemma finrank_cspZ : Module.finrank (ZRing W) (PZ W).toExtension.CotangentSpace = 2 := by
  rw [Module.finrank_eq_card_basis (PZ W).cotangentSpaceBasis]; rfl
lemma finrank_cspY : Module.finrank (YRing W) (PY W).toExtension.CotangentSpace = 2 := by
  rw [Module.finrank_eq_card_basis (PY W).cotangentSpaceBasis]; rfl

/-- The basis `[F]` of `I/I²` on `D₊Z`. -/
def ebZ : Basis (Fin (Module.finrank (ZRing W) (PZ W).toExtension.Cotangent)) (ZRing W)
    (PZ W).toExtension.Cotangent :=
  (adjoinRootPresBasis (zPoly W) (zPoly_monic W)).reindex (finCongr (finrank_cotZ W).symm)
/-- The basis `(dx, dy)` of `Ω ⊗ O` on `D₊Z`. -/
def fbZ : Basis (Fin (Module.finrank (ZRing W) (PZ W).toExtension.CotangentSpace)) (ZRing W)
    (PZ W).toExtension.CotangentSpace :=
  (PZ W).cotangentSpaceBasis.reindex (optFin.trans (finCongr (finrank_cspZ W).symm))
/-- The basis `[G]` of `I/I²` on `D₊Y`. -/
def ebY : Basis (Fin (Module.finrank (YRing W) (PY W).toExtension.Cotangent)) (YRing W)
    (PY W).toExtension.Cotangent :=
  (adjoinRootPresBasis (yPoly W) (yPoly_monic W)).reindex (finCongr (finrank_cotY W).symm)
/-- The basis `(dx', dz)` of `Ω ⊗ O` on `D₊Y`. -/
def fbY : Basis (Fin (Module.finrank (YRing W) (PY W).toExtension.CotangentSpace)) (YRing W)
    (PY W).toExtension.CotangentSpace :=
  (PY W).cotangentSpaceBasis.reindex (optFin.trans (finCongr (finrank_cspY W).symm))

/-- **The generator of `ω` on `D₊Z`**: `dx ∧ dy ⊗ F^∨`. -/
def ηZ : cotangentDetLine (PZ W) := gen (ebZ W) (fbZ W)
/-- **The generator of `ω` on `D₊Y`**: `dx' ∧ dz ⊗ G^∨`. -/
def ηY : cotangentDetLine (PY W) := gen (ebY W) (fbY W)

/-! ### The localised generators -/

lemma hfZ : MvPolynomial.aeval (R := k) (PZ W).val
    (MvPolynomial.X (some ()) : MvPolynomial (Option Unit) k) = yZ W := by
  rw [MvPolynomial.aeval_X]; rfl
lemma hfY : MvPolynomial.aeval (R := k) (PY W).val
    (MvPolynomial.X (some ()) : MvPolynomial (Option Unit) k) = zY W := by
  rw [MvPolynomial.aeval_X]; rfl

/-- The complement of `PZ → Zloc`, with the lift `y` of `y`. -/
def CZ := locComplement (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) (hfZ W)
/-- The complement of `PY → Yloc`, with the lift `z` of `z`. -/
def CY := locComplement (OvRing W) (zY W) (PY W) (MvPolynomial.X (some ())) (hfY W)

/-- `([F], [yT − 1])`. -/
def ebZl := (CZ W).sE.top (ebZ W)
/-- `(dx, dy, d(yT − 1))`. -/
def fbZl := (CZ W).sF.top (fbZ W)
/-- `([G], [zT' − 1])`. -/
def ebYl := (CY W).sE.top (ebY W)
/-- `(dx', dz, d(zT' − 1))`. -/
def fbYl := (CY W).sF.top (fbY W)

theorem locIso_ηZ :
    locIso (OvRing W) (yZ W) (PZ W) (1 ⊗ₜ ηZ W) = gen (ebZl W) (fbZl W) :=
  locIso_tmul _ _ _ (CZ W) _ _

theorem locIso_ηY :
    locIso (OvRing W) (zY W) (PY W) (1 ⊗ₜ ηY W) = gen (ebYl W) (fbYl W) :=
  locIso_tmul _ _ _ (CY W) _ _

/-! ### Values of the localised bases -/

lemma mk_mul_add {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Algebra.Generators R S ι) (A B p q : P.Ring) (hp : p ∈ P.toExtension.ker)
    (hq : q ∈ P.toExtension.ker) (h : A * p + B * q ∈ P.toExtension.ker) :
    Algebra.Extension.Cotangent.mk (⟨A * p + B * q, h⟩ : P.toExtension.ker) =
      algebraMap P.Ring S A • Algebra.Extension.Cotangent.mk (⟨p, hp⟩ : P.toExtension.ker) +
        algebraMap P.Ring S B • Algebra.Extension.Cotangent.mk (⟨q, hq⟩ : P.toExtension.ker) := by
  have : (⟨A * p + B * q, h⟩ : P.toExtension.ker) = A • ⟨p, hp⟩ + B • ⟨q, hq⟩ := by
    apply Subtype.ext; simp
  rw [this, map_add, map_smul, map_smul, algebraMap_smul, algebraMap_smul]

lemma finrank_EZl : finrank (OvRing W) (Zloc W).toExtension.Cotangent = 2 := by
  rw [(CZ W).sE.finrank_eq (ebZ W), finrank_cotZ]
lemma finrank_EYl : finrank (OvRing W) (Yloc W).toExtension.Cotangent = 2 := by
  rw [(CY W).sE.finrank_eq (ebY W), finrank_cotY]
lemma finrank_FZl : finrank (OvRing W) (Zloc W).toExtension.CotangentSpace = 3 := by
  rw [(CZ W).sF.finrank_eq (fbZ W), finrank_cspZ]
lemma finrank_FYl : finrank (OvRing W) (Yloc W).toExtension.CotangentSpace = 3 := by
  rw [(CY W).sF.finrank_eq (fbY W), finrank_cspY]

lemma ebZ_apply (j) : ebZ W j = eqnCls (PZ W) (eqnMv (zPoly W)) (adjoinRootPres_ker (zPoly W)) := by
  simp [ebZ, adjoinRootPresBasis]
lemma ebY_apply (j) : ebY W j = eqnCls (PY W) (eqnMv (yPoly W)) (adjoinRootPres_ker (yPoly W)) := by
  simp [ebY, adjoinRootPresBasis]

lemma ebZl_zero : ebZl W ((finCongr (finrank_EZl W)).symm 0) =
    locU (OvRing W) (yZ W) (PZ W) (eqnCls (PZ W) (eqnMv (zPoly W)) (adjoinRootPres_ker (zPoly W))) := by
  have hidx : (finCongr (finrank_EZl W)).symm 0 = Fin.cast ((CZ W).sE.finrank_eq (ebZ W)).symm
      (Fin.castAdd 1 (Fin.cast (finrank_cotZ W).symm 0)) := Fin.ext (by simp)
  rw [ebZl, hidx, SplitBC.top_castAdd, ebZ_apply]

lemma ebZl_one : ebZl W ((finCongr (finrank_EZl W)).symm 1) =
    locCls (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) (hfZ W) := by
  have hidx : (finCongr (finrank_EZl W)).symm 1 = Fin.cast ((CZ W).sE.finrank_eq (ebZ W)).symm
      (Fin.natAdd (finrank (ZRing W) (PZ W).toExtension.Cotangent) 0) :=
    Fin.ext (by simp [finrank_cotZ])
  rw [ebZl, hidx, SplitBC.top_natAdd]
  rfl

lemma ebYl_zero : ebYl W ((finCongr (finrank_EYl W)).symm 0) =
    locU (OvRing W) (zY W) (PY W) (eqnCls (PY W) (eqnMv (yPoly W)) (adjoinRootPres_ker (yPoly W))) := by
  have hidx : (finCongr (finrank_EYl W)).symm 0 = Fin.cast ((CY W).sE.finrank_eq (ebY W)).symm
      (Fin.castAdd 1 (Fin.cast (finrank_cotY W).symm 0)) := Fin.ext (by simp)
  rw [ebYl, hidx, SplitBC.top_castAdd, ebY_apply]

lemma ebYl_one : ebYl W ((finCongr (finrank_EYl W)).symm 1) =
    locCls (OvRing W) (zY W) (PY W) (MvPolynomial.X (some ())) (hfY W) := by
  have hidx : (finCongr (finrank_EYl W)).symm 1 = Fin.cast ((CY W).sE.finrank_eq (ebY W)).symm
      (Fin.natAdd (finrank (YRing W) (PY W).toExtension.Cotangent) 0) :=
    Fin.ext (by simp [finrank_cotY])
  rw [ebYl, hidx, SplitBC.top_natAdd]
  rfl

lemma fbZ_zero : fbZ W (Fin.cast (finrank_cspZ W).symm 0) = (PZ W).cotangentSpaceBasis none := by
  simp [fbZ, optFin]
lemma fbZ_one : fbZ W (Fin.cast (finrank_cspZ W).symm 1) =
    (PZ W).cotangentSpaceBasis (some ()) := by
  simp [fbZ, optFin]
lemma fbY_zero : fbY W (Fin.cast (finrank_cspY W).symm 0) = (PY W).cotangentSpaceBasis none := by
  simp [fbY, optFin]
lemma fbY_one : fbY W (Fin.cast (finrank_cspY W).symm 1) =
    (PY W).cotangentSpaceBasis (some ()) := by
  simp [fbY, optFin]

lemma fbZl_zero : fbZl W ((finCongr (finrank_FZl W)).symm 0) =
    (Zloc W).cotangentSpaceBasis (Sum.inr none) := by
  have hidx : (finCongr (finrank_FZl W)).symm 0 = Fin.cast ((CZ W).sF.finrank_eq (fbZ W)).symm
      (Fin.castAdd 1 (Fin.cast (finrank_cspZ W).symm 0)) := Fin.ext (by simp)
  rw [fbZl, hidx, SplitBC.top_castAdd, fbZ_zero]
  exact locV_basis (OvRing W) (yZ W) (PZ W) none

lemma fbZl_one : fbZl W ((finCongr (finrank_FZl W)).symm 1) =
    (Zloc W).cotangentSpaceBasis (Sum.inr (some ())) := by
  have hidx : (finCongr (finrank_FZl W)).symm 1 = Fin.cast ((CZ W).sF.finrank_eq (fbZ W)).symm
      (Fin.castAdd 1 (Fin.cast (finrank_cspZ W).symm 1)) := Fin.ext (by simp)
  rw [fbZl, hidx, SplitBC.top_castAdd, fbZ_one]
  exact locV_basis (OvRing W) (yZ W) (PZ W) (some ())

lemma fbZl_two : fbZl W ((finCongr (finrank_FZl W)).symm 2) =
    (Zloc W).toExtension.cotangentComplex
      (locCls (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) (hfZ W)) := by
  have hidx : (finCongr (finrank_FZl W)).symm 2 = Fin.cast ((CZ W).sF.finrank_eq (fbZ W)).symm
      (Fin.natAdd (finrank (ZRing W) (PZ W).toExtension.CotangentSpace) 0) :=
    Fin.ext (by simp [finrank_cspZ])
  rw [fbZl, hidx, SplitBC.top_natAdd]
  rfl

lemma fbYl_zero : fbYl W ((finCongr (finrank_FYl W)).symm 0) =
    (Yloc W).cotangentSpaceBasis (Sum.inr none) := by
  have hidx : (finCongr (finrank_FYl W)).symm 0 = Fin.cast ((CY W).sF.finrank_eq (fbY W)).symm
      (Fin.castAdd 1 (Fin.cast (finrank_cspY W).symm 0)) := Fin.ext (by simp)
  rw [fbYl, hidx, SplitBC.top_castAdd, fbY_zero]
  exact locV_basis (OvRing W) (zY W) (PY W) none

lemma fbYl_one : fbYl W ((finCongr (finrank_FYl W)).symm 1) =
    (Yloc W).cotangentSpaceBasis (Sum.inr (some ())) := by
  have hidx : (finCongr (finrank_FYl W)).symm 1 = Fin.cast ((CY W).sF.finrank_eq (fbY W)).symm
      (Fin.castAdd 1 (Fin.cast (finrank_cspY W).symm 1)) := Fin.ext (by simp)
  rw [fbYl, hidx, SplitBC.top_castAdd, fbY_one]
  exact locV_basis (OvRing W) (zY W) (PY W) (some ())

lemma fbYl_two : fbYl W ((finCongr (finrank_FYl W)).symm 2) =
    (Yloc W).toExtension.cotangentComplex
      (locCls (OvRing W) (zY W) (PY W) (MvPolynomial.X (some ())) (hfY W)) := by
  have hidx : (finCongr (finrank_FYl W)).symm 2 = Fin.cast ((CY W).sF.finrank_eq (fbY W)).symm
      (Fin.natAdd (finrank (YRing W) (PY W).toExtension.CotangentSpace) 0) :=
    Fin.ext (by simp [finrank_cspY])
  rw [fbYl, hidx, SplitBC.top_natAdd]
  rfl

/-! ### The map of conormal modules -/

/-- The coefficient of `[yT − 1]` in `φ([G])`. -/
def c₁ : (Zloc W).Ring :=
  MvPolynomial.C W.a₁ * MvPolynomial.X (Sum.inl ()) ^ 2 * MvPolynomial.X (Sum.inr none) +
    MvPolynomial.C W.a₃ * MvPolynomial.X (Sum.inl ()) ^ 2 + MvPolynomial.X (Sum.inl ()) +
    MvPolynomial.X (Sum.inl ()) ^ 2 * MvPolynomial.X (Sum.inr (some ()))

lemma φ_G : (φhom W).toAlgHom (MvPolynomial.rename Sum.inr (eqnMv (yPoly W))) =
    MvPolynomial.X (Sum.inl ()) ^ 3 * MvPolynomial.rename Sum.inr (eqnMv (zPoly W)) +
      c₁ W * locRel (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) := by
  rw [eqnMv_yPoly, eqnMv_zPoly, Algebra.Generators.Hom.toAlgHom, MvPolynomial.aeval_rename]
  simp only [Gmv, Fmv, c₁, locRel, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C, MvPolynomial.rename_X, MvPolynomial.rename_C, Function.comp_apply,
    φhom, φval, MvPolynomial.algebraMap_eq]
  ring

lemma φ_rel : (φhom W).toAlgHom (locRel (OvRing W) (zY W) (PY W) (MvPolynomial.X (some ()))) =
    locRel (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) := by
  rw [Algebra.Generators.Hom.toAlgHom]
  simp only [locRel, map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
    Function.comp_apply, φhom, φval, MvPolynomial.rename_X]
  ring

lemma gen_hom_mem_ker {R S S' ι ι' : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [CommRing S'] [Algebra R S'] [Algebra S S'] [IsScalarTower R S S']
    (P : Algebra.Generators R S ι) (P' : Algebra.Generators R S' ι') (f : P.Hom P') (x : P.Ring)
    (hx : x ∈ P.toExtension.ker) : f.toAlgHom x ∈ P'.toExtension.ker := by
  rw [Algebra.Extension.ker, RingHom.mem_ker] at hx ⊢
  simp only [Algebra.Generators.toExtension_Ring, Algebra.Generators.algebraMap_eq] at hx ⊢
  change MvPolynomial.aeval P'.val (f.toAlgHom x) = 0
  rw [f.algebraMap_toAlgHom]
  change algebraMap S S' (MvPolynomial.aeval P.val x) = 0
  change MvPolynomial.aeval P.val x = 0 at hx
  rw [hx, map_zero]

lemma algebraMap_Xinl : algebraMap (Zloc W).Ring (OvRing W) (MvPolynomial.X (Sum.inl ())) =
    ovY W (-1) := by
  rw [Algebra.Generators.algebraMap_eq]
  change MvPolynomial.aeval (Zloc W).val (MvPolynomial.X (Sum.inl ())) = _
  rw [MvPolynomial.aeval_X, Zloc_val_inl]

lemma mapU_e0 : mapU (Yloc W) (Zloc W) (φhom W) (ebYl W ((finCongr (finrank_EYl W)).symm 0)) =
    ovY W (-1) ^ 3 • ebZl W ((finCongr (finrank_EZl W)).symm 0) +
      algebraMap (Zloc W).Ring (OvRing W) (c₁ W) • ebZl W ((finCongr (finrank_EZl W)).symm 1) := by
  rw [ebYl_zero, ebZl_zero, ebZl_one, locCls, eqnCls, eqnCls, locU, locU, mapU,
    Algebra.Extension.Cotangent.map_mk, Algebra.Extension.Cotangent.map_mk,
    Algebra.Extension.Cotangent.map_mk]
  have key : ∀ (v w : (Zloc W).Ring) (hv : v ∈ (Zloc W).toExtension.ker)
      (hw : w ∈ (Zloc W).toExtension.ker), v = w →
      Algebra.Extension.Cotangent.mk (P := (Zloc W).toExtension) ⟨v, hv⟩ =
        Algebra.Extension.Cotangent.mk ⟨w, hw⟩ := by
    rintro v w hv hw rfl; rfl
  have hval : (φhom W).toExtensionHom.toAlgHom
      (((Algebra.Generators.localizationAway (OvRing W) (zY W)).toComp (PY W)).toExtensionHom.toAlgHom
        (eqnMv (yPoly W))) =
      MvPolynomial.X (Sum.inl ()) ^ 3 * (show (Zloc W).Ring from
        (((Algebra.Generators.localizationAway (OvRing W) (yZ W)).toComp (PZ W)).toExtensionHom.toAlgHom
          (eqnMv (zPoly W)))) + c₁ W * locRel (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) := by
    simp only [Algebra.Generators.Hom.toExtensionHom_toAlgHom_apply,
      Algebra.Generators.toComp_toAlgHom]
    exact φ_G W
  have ha := gen_hom_mem_ker (PZ W) (Zloc W)
    ((Algebra.Generators.localizationAway (OvRing W) (yZ W)).toComp (PZ W)) (eqnMv (zPoly W))
    (eqn_mem_ker _ _ (adjoinRootPres_ker (zPoly W)))
  have hr := locRel_mem (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) (hfZ W)
  refine (key _ _ _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hr))
    hval).trans ?_
  rw [mk_mul_add (Zloc W) _ _ _ _ ha hr, map_pow, algebraMap_Xinl]
  rfl

lemma mapU_e1 : mapU (Yloc W) (Zloc W) (φhom W) (ebYl W ((finCongr (finrank_EYl W)).symm 1)) =
    ebZl W ((finCongr (finrank_EZl W)).symm 1) := by
  rw [ebYl_one, ebZl_one, locCls, locCls, mapU, Algebra.Extension.Cotangent.map_mk]
  congr 1
  apply Subtype.ext
  exact φ_rel W

lemma ovY_neg_one_isUnit : IsUnit (ovY W (-1)) :=
  ⟨⟨ovY W (-1), ovY W 1, by rw [← ovY_add]; simp [ovY_zero],
    by rw [← ovY_add]; simp [ovY_zero]⟩, rfl⟩

/-! ### The determinant of `φ` on `I/I²` -/

lemma hEE : finrank (OvRing W) (Zloc W).toExtension.Cotangent =
    finrank (OvRing W) (Yloc W).toExtension.Cotangent := (finrank_EZl W).trans (finrank_EYl W).symm

/-- `φ(ebYl)`, indexed like `ebZl`. -/
def vE : Fin (finrank (OvRing W) (Zloc W).toExtension.Cotangent) → (Zloc W).toExtension.Cotangent :=
  fun j => mapU (Yloc W) (Zloc W) (φhom W) (ebYl W (Fin.cast (hEE W) j))

lemma det_vE : (ebZl W).det (vE W) = ovY W (-1) ^ 3 := by
  have h0 : vE W ((finCongr (finrank_EZl W)).symm 0) =
      ovY W (-1) ^ 3 • ebZl W ((finCongr (finrank_EZl W)).symm 0) +
        algebraMap (Zloc W).Ring (OvRing W) (c₁ W) • ebZl W ((finCongr (finrank_EZl W)).symm 1) := by
    rw [vE, show Fin.cast (hEE W) ((finCongr (finrank_EZl W)).symm 0) =
      (finCongr (finrank_EYl W)).symm 0 from Fin.ext (by simp)]
    exact mapU_e0 W
  have h1 : vE W ((finCongr (finrank_EZl W)).symm 1) =
      (0 : OvRing W) • ebZl W ((finCongr (finrank_EZl W)).symm 0) +
        (1 : OvRing W) • ebZl W ((finCongr (finrank_EZl W)).symm 1) := by
    rw [vE, show Fin.cast (hEE W) ((finCongr (finrank_EZl W)).symm 1) =
      (finCongr (finrank_EYl W)).symm 1 from Fin.ext (by simp), mapU_e1, zero_smul, zero_add,
      one_smul]
  rw [det_two_of (ebZl W) (finCongr (finrank_EZl W)) (vE W) _ _ _ _ h0 h1]
  ring

lemma mapU_bijective : Function.Bijective (mapU (Yloc W) (Zloc W) (φhom W)) := by
  have hb := (Basis.is_basis_iff_det (ebZl W) (v := vE W)).mpr
    (by rw [det_vE]; exact (ovY_neg_one_isUnit W).pow 3)
  constructor
  · refine injective_of_basis_linearIndependent ((ebYl W).reindex (finCongr (hEE W).symm)) _ ?_
    have hfam : ⇑(mapU (Yloc W) (Zloc W) (φhom W)) ∘ ⇑((ebYl W).reindex (finCongr (hEE W).symm)) =
        vE W := by
      funext j
      simp only [Function.comp_apply, Basis.reindex_apply, finCongr_symm, Equiv.symm_symm,
        finCongr_apply, vE]
    rw [hfam]
    exact hb.1
  · intro y
    have hy : y ∈ Submodule.span (OvRing W) (Set.range (vE W)) := by rw [hb.2]; trivial
    have hle : Submodule.span (OvRing W) (Set.range (vE W)) ≤
        LinearMap.range (mapU (Yloc W) (Zloc W) (φhom W)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    exact hle hy

/-! ### The Jacobian of `φ` -/

lemma repr_d_locClsZ (r : Unit ⊕ Option Unit) :
    (Zloc W).cotangentSpaceBasis.repr ((Zloc W).toExtension.cotangentComplex
      (locCls (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) (hfZ W))) r =
      MvPolynomial.aeval (Zloc W).val
        (MvPolynomial.pderiv r (locRel (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())))) := by
  rw [locCls, Algebra.Extension.cotangentComplex_mk,
    Algebra.Generators.cotangentSpaceBasis_repr_one_tmul]

/-- The values `t = 1/y`, `x`, `y` of the variables of `Zloc`. -/
lemma Zloc_aeval_pderiv_locRel (r : Unit ⊕ Option Unit) :
    MvPolynomial.aeval (Zloc W).val
        (MvPolynomial.pderiv r (locRel (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())))) =
      match r with
      | Sum.inl _ => ovY W 1
      | Sum.inr none => 0
      | Sum.inr (some _) => ovY W (-1) := by
  have hv : (PZ W).val (some ()) = yZ W := rfl
  rcases r with u | _ | ⟨⟨⟩⟩
  · obtain rfl : u = () := rfl
    simp [locRel, MvPolynomial.pderiv_X, hv, algebraMap_yZ]
  · simp [locRel, MvPolynomial.pderiv_X]
  · simp [locRel, MvPolynomial.pderiv_X, invSelf_yZ]

lemma algebraMap_valZ_none : algebraMap (ZRing W) (OvRing W) ((PZ W).val none) =
    AdjoinRoot.root (ovPoly W) := by
  change resZ W (AdjoinRoot.root _) = _
  rw [resZ_root]

lemma mapV_x' : mapV (Yloc W) (Zloc W) (φhom W) ((Yloc W).cotangentSpaceBasis (Sum.inr none)) =
    ovY W (-1) • fbZl W ((finCongr (finrank_FZl W)).symm 0) +
      (-(AdjoinRoot.root (ovPoly W) * ovY W (-1) ^ 2)) • fbZl W ((finCongr (finrank_FZl W)).symm 1) +
      (AdjoinRoot.root (ovPoly W) * ovY W (-1)) • fbZl W ((finCongr (finrank_FZl W)).symm 2) := by
  rw [fbZl_zero, fbZl_one, fbZl_two]
  refine (Zloc W).cotangentSpaceBasis.ext_elem fun r => ?_
  rw [Algebra.Generators.repr_CotangentSpaceMap]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
    repr_d_locClsZ, Zloc_aeval_pderiv_locRel, smul_eq_mul]
  have hst : ovY W 1 * ovY W (-1) = 1 := ovY_mul_neg W 1
  rcases r with u | _ | ⟨⟨⟩⟩
  · obtain rfl : u = () := rfl
    simp [φhom, φval, MvPolynomial.pderiv_X, algebraMap_valZ_none]
    linear_combination (-(AdjoinRoot.root (ovPoly W))) * hst
  · simp [φhom, φval, MvPolynomial.pderiv_X, invSelf_yZ]
  · simp [φhom, φval, MvPolynomial.pderiv_X, invSelf_yZ]
    ring

lemma mapV_z : mapV (Yloc W) (Zloc W) (φhom W) ((Yloc W).cotangentSpaceBasis (Sum.inr (some ()))) =
    (0 : OvRing W) • fbZl W ((finCongr (finrank_FZl W)).symm 0) +
      (-(ovY W (-1) ^ 2)) • fbZl W ((finCongr (finrank_FZl W)).symm 1) +
      ovY W (-1) • fbZl W ((finCongr (finrank_FZl W)).symm 2) := by
  rw [fbZl_zero, fbZl_one, fbZl_two]
  refine (Zloc W).cotangentSpaceBasis.ext_elem fun r => ?_
  rw [Algebra.Generators.repr_CotangentSpaceMap]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Basis.repr_self,
    repr_d_locClsZ, Zloc_aeval_pderiv_locRel, smul_eq_mul]
  have hst : ovY W 1 * ovY W (-1) = 1 := ovY_mul_neg W 1
  rcases r with u | _ | ⟨⟨⟩⟩
  · obtain rfl : u = () := rfl
    simp [φhom, φval, MvPolynomial.pderiv_X, invSelf_yZ]
    linear_combination -hst
  · simp [φhom, φval, MvPolynomial.pderiv_X, invSelf_yZ]
  · simp [φhom, φval, MvPolynomial.pderiv_X, invSelf_yZ]
    ring

lemma mapU_locCls : mapU (Yloc W) (Zloc W) (φhom W)
      (locCls (OvRing W) (zY W) (PY W) (MvPolynomial.X (some ())) (hfY W)) =
    locCls (OvRing W) (yZ W) (PZ W) (MvPolynomial.X (some ())) (hfZ W) := by
  rw [locCls, locCls, mapU, Algebra.Extension.Cotangent.map_mk]
  congr 1
  apply Subtype.ext
  exact φ_rel W

lemma mapV_dlocCls : mapV (Yloc W) (Zloc W) (φhom W) ((Yloc W).toExtension.cotangentComplex
      (locCls (OvRing W) (zY W) (PY W) (MvPolynomial.X (some ())) (hfY W))) =
    (0 : OvRing W) • fbZl W ((finCongr (finrank_FZl W)).symm 0) +
      (0 : OvRing W) • fbZl W ((finCongr (finrank_FZl W)).symm 1) +
      (1 : OvRing W) • fbZl W ((finCongr (finrank_FZl W)).symm 2) := by
  rw [mapV, Algebra.Extension.CotangentSpace.map_cotangentComplex]
  change (Zloc W).toExtension.cotangentComplex (mapU (Yloc W) (Zloc W) (φhom W) _) = _
  rw [mapU_locCls, fbZl_two]
  simp

lemma hFF : finrank (OvRing W) (Zloc W).toExtension.CotangentSpace =
    finrank (OvRing W) (Yloc W).toExtension.CotangentSpace := (finrank_FZl W).trans (finrank_FYl W).symm

/-- `φ(fbYl)`, indexed like `fbZl`. -/
def vF : Fin (finrank (OvRing W) (Zloc W).toExtension.CotangentSpace) →
    (Zloc W).toExtension.CotangentSpace :=
  fun j => mapV (Yloc W) (Zloc W) (φhom W) (fbYl W (Fin.cast (hFF W) j))

lemma det_vF : (fbZl W).det (vF W) = -(ovY W (-1) ^ 3) := by
  have h0 := (show vF W ((finCongr (finrank_FZl W)).symm 0) =
      vF W ((finCongr (finrank_FZl W)).symm 0) from rfl)
  conv_rhs at h0 => rw [vF, show Fin.cast (hFF W) ((finCongr (finrank_FZl W)).symm 0) =
      (finCongr (finrank_FYl W)).symm 0 from Fin.ext (by simp), fbYl_zero, mapV_x']
  have h1 := (show vF W ((finCongr (finrank_FZl W)).symm 1) =
      vF W ((finCongr (finrank_FZl W)).symm 1) from rfl)
  conv_rhs at h1 => rw [vF, show Fin.cast (hFF W) ((finCongr (finrank_FZl W)).symm 1) =
      (finCongr (finrank_FYl W)).symm 1 from Fin.ext (by simp), fbYl_one, mapV_z]
  have h2 := (show vF W ((finCongr (finrank_FZl W)).symm 2) =
      vF W ((finCongr (finrank_FZl W)).symm 2) from rfl)
  conv_rhs at h2 => rw [vF, show Fin.cast (hFF W) ((finCongr (finrank_FZl W)).symm 2) =
      (finCongr (finrank_FYl W)).symm 2 from Fin.ext rfl, fbYl_two, mapV_dlocCls]
  rw [det_three_of (fbZl W) (finCongr (finrank_FZl W)) (vF W) _ _ _ _ _ _ _ _ _ h0 h1 h2,
    Matrix.det_fin_three]
  simp
  ring

lemma mapV_bijective : Function.Bijective (mapV (Yloc W) (Zloc W) (φhom W)) := by
  have hb := (Basis.is_basis_iff_det (fbZl W) (v := vF W)).mpr
    (by rw [det_vF]; exact ((ovY_neg_one_isUnit W).pow 3).neg)
  constructor
  · refine injective_of_basis_linearIndependent ((fbYl W).reindex (finCongr (hFF W).symm)) _ ?_
    have hfam : ⇑(mapV (Yloc W) (Zloc W) (φhom W)) ∘ ⇑((fbYl W).reindex (finCongr (hFF W).symm)) =
        vF W := by
      funext j
      simp only [Function.comp_apply, Basis.reindex_apply, finCongr_symm, Equiv.symm_symm,
        finCongr_apply, vF]
    rw [hfam]
    exact hb.1
  · intro y
    have hy : y ∈ Submodule.span (OvRing W) (Set.range (vF W)) := by rw [hb.2]; trivial
    have hle : Submodule.span (OvRing W) (Set.range (vF W)) ≤
        LinearMap.range (mapV (Yloc W) (Zloc W) (φhom W)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨_, rfl⟩
    exact hle hy

/-! ### The transition of `ω` on the overlap -/

instance freeZl : Module.Free (OvRing W) (Zloc W).toExtension.Cotangent := .of_basis (ebZl W)
instance finiteZl : Module.Finite (OvRing W) (Zloc W).toExtension.Cotangent := .of_basis (ebZl W)
instance freeYl : Module.Free (OvRing W) (Yloc W).toExtension.Cotangent := .of_basis (ebYl W)
instance finiteYl : Module.Finite (OvRing W) (Yloc W).toExtension.Cotangent := .of_basis (ebYl W)

/-- **The transition function of `ω = det T^∨` between the two charts is `−1`.** The canonical
isomorphism of determinant lines of the cotangent complex, between the two presentations of the
overlap, sends the localised generator `dx' ∧ dz ⊗ G^∨` to `−(dx ∧ dy ⊗ F^∨)`. -/
theorem omega_transition :
    canonicalIso (Yloc W) (Zloc W) (gen (ebYl W) (fbYl W)) = -gen (ebZl W) (fbZl W) := by
  rw [canonicalIso_map (Yloc W) (Zloc W) (φhom W) (mapU_bijective W) (mapV_bijective W)]
  set uE := LinearEquiv.ofBijective _ (mapU_bijective W)
  set vE' := LinearEquiv.ofBijective _ (mapV_bijective W)
  have hU : ⇑(mapBasis uE (ebYl W)) = vE W := by
    funext j; rw [mapBasis_apply]; rfl
  have hV : ⇑(mapBasis vE' (fbYl W)) = vF W := by
    funext j; rw [mapBasis_apply]; rfl
  have dU : (ebZl W).det (mapBasis uE (ebYl W)) = ovY W (-1) ^ 3 := by rw [hU, det_vE]
  have dV : (fbZl W).det (mapBasis vE' (fbYl W)) = -(ovY W (-1) ^ 3) := by rw [hV, det_vF]
  have dU' : (mapBasis uE (ebYl W)).det (ebZl W) = ovY W 1 ^ 3 := by
    have h := Basis_det_mul_det (ebZl W) (mapBasis uE (ebYl W))
    rw [dU] at h
    have hst : ovY W (-1) * ovY W 1 = 1 := by rw [← ovY_add]; simp [ovY_zero]
    linear_combination (ovY W 1 ^ 3) * h - ((mapBasis uE (ebYl W)).det (ebZl W)) *
      (ovY W (-1) ^ 2 * ovY W 1 ^ 2 + ovY W (-1) * ovY W 1 + 1) * hst
  rw [gen_change (ebZl W) (mapBasis uE (ebYl W)) (fbZl W) (mapBasis vE' (fbYl W)), dV, dU']
  have hst : ovY W (-1) * ovY W 1 = 1 := by rw [← ovY_add]; simp [ovY_zero]
  have : -(ovY W (-1) ^ 3) * ovY W 1 ^ 3 = -1 := by
    linear_combination (-(ovY W (-1) ^ 2 * ovY W 1 ^ 2 + ovY W (-1) * ovY W 1 + 1)) * hst
  rw [this]
  exact neg_one_smul (OvRing W) (gen (ebZl W) (fbZl W))

/-! ### `ω` as a glued line, and its trivialisation -/

/-- **The trivialisation of `ω`.** `ω_{E_W/S}` is glued from the chart lines
`cotangentDetLine (PZ W)` and `cotangentDetLine (PY W)`, along
`Ov ⊗ ω(D₊Y) ≅ ω(Ov) ≅ ω(Ov) ≅ Ov ⊗ ω(D₊Z)`. This gluing is made of `locIso` and the
presentation-independent `canonicalIso`. The chart generators `ηY = dx' ∧ dz ⊗ G^∨` and
`−ηZ = −(dx ∧ dy ⊗ F^∨)` agree under it, so together they form a nowhere-vanishing global section
of `ω`. Classically this section is the invariant differential `dx/(2y + a₁x + a₃)`, since
`∂F/∂y = −(2y + a₁x + a₃)`. -/
theorem omega_trivialization :
    canonicalIso (Yloc W) (Zloc W) (locIso (OvRing W) (zY W) (PY W) (1 ⊗ₜ ηY W)) =
      -locIso (OvRing W) (yZ W) (PZ W) (1 ⊗ₜ ηZ W) := by
  rw [locIso_ηY, locIso_ηZ]
  exact omega_transition W

/-- The chart generators are bases of the chart lines. -/
theorem ηZ_basis : genBasis (ebZ W) (fbZ W) 0 = ηZ W := genBasis_apply _ _ _
theorem ηY_basis : genBasis (ebY W) (fbY W) 0 = ηY W := genBasis_apply _ _ _

end ArithCoh.UniversalWeierstrass
