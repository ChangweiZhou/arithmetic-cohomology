import RequestProject.Deligne.TwoChartHR
import RequestProject.Deligne.FieldCover

/-!
# A06 M3: `P1Cover` and chart sections from two affine charts of a scheme over a field

`SchemeP1Chart φ`: two affine opens `U ⊔ V = ⊤` of a scheme `X` over a field `k`, with
`x ∈ Γ(U)`, `y ∈ Γ(V)`, `U ⊓ V = D(x) = D(y)` and `x y = 1` on the overlap. Proved:
* `hloc0`/`hloc1` (the overlap is the localization at `x`, resp. `y`:
  `IsAffineOpen.isLocalization_of_eq_basicOpen`), `inj0`/`inj1` (restriction is injective when
  `Γ(U)` is torsion-free over `k[x]`);
* `cover : P1Cover k` (`P1Cover.ofField`) when `Γ(U)`, `Γ(V)` are finite torsion-free over
  `k[x]`, `k[y]`;
* `frameSections`: local frames of an `𝒪_X`-module on `U`, `V` with transition `w` give
  `ChartSections` against `r0 = ρ0`, `r1 = w ρ1`.
-/

noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Polynomial
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.Geom

namespace ArithCoh.Deligne.A06
universe u

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- **Two affine charts of a scheme over `k` glued like `ℙ¹`**: `U ⊔ V = ⊤`,
`U ⊓ V = D(x) = D(y)`, and `x y = 1` on the overlap. -/
structure SchemeP1Chart (_φ : k →+* Γ(X, ⊤)) where
  U : X.Opens
  V : X.Opens
  affU : IsAffineOpen U
  affV : IsAffineOpen V
  sup : U ⊔ V = ⊤
  x : Γ(X, U)
  y : Γ(X, V)
  infx : U ⊓ V = X.basicOpen x
  infy : U ⊓ V = X.basicOpen y
  xy : resO inf_le_left x * resO inf_le_right y = 1

/-- Sections of `𝒪_X` over `W`, as a `k`-algebra through `φ`. -/
def Sec (φ : k →+* Γ(X, ⊤)) (W : X.Opens) : Type u := Γ(X, W)
instance (φ : k →+* Γ(X, ⊤)) (W : X.Opens) : CommRing (Sec φ W) :=
  inferInstanceAs (CommRing Γ(X, W))
instance (φ : k →+* Γ(X, ⊤)) (W : X.Opens) : Algebra k (Sec φ W) := (baseSecHom φ W).toAlgebra

/-- A local frame of `L` gives `k`-linear section identifications `Γ(W, L) ≃ Γ(W, 𝒪)`. -/
def frameLin (φ : k →+* Γ(X, ⊤)) (L : X.Modules) {W0 : X.Opens} (t : ModuleTrivialOn L W0)
    (W : X.Opens) (hW : W ≤ W0) : RSec (baseAction φ L) W ≃ₗ[k] Sec φ W where
  toFun s := t.e W hW s
  invFun s := (t.e W hW).symm s
  map_add' := map_add _
  map_smul' r s := (t.e W hW).map_smul (baseSec φ W r) s
  left_inv s := (t.e W hW).symm_apply_apply s
  right_inv s := (t.e W hW).apply_symm_apply s

namespace SchemeP1Chart
variable {φ : k →+* Γ(X, ⊤)} (Ch : SchemeP1Chart φ)

/-- Chart rings, as type synonyms carrying the `k`- and `k[x]`-algebra structures. -/
def A0 : Type u := Sec φ Ch.U
def A1 : Type u := Sec φ Ch.V
def A01 : Type u := Sec φ (Ch.U ⊓ Ch.V)

instance : CommRing Ch.A0 := inferInstanceAs (CommRing (Sec φ Ch.U))
instance : CommRing Ch.A1 := inferInstanceAs (CommRing (Sec φ Ch.V))
instance : CommRing Ch.A01 := inferInstanceAs (CommRing (Sec φ (Ch.U ⊓ Ch.V)))
instance : Algebra k Ch.A0 := inferInstanceAs (Algebra k (Sec φ Ch.U))
instance : Algebra k Ch.A1 := inferInstanceAs (Algebra k (Sec φ Ch.V))
instance : Algebra k Ch.A01 := inferInstanceAs (Algebra k (Sec φ (Ch.U ⊓ Ch.V)))
instance : Algebra k[X] Ch.A0 := (eval₂RingHom (baseSecHom φ Ch.U) Ch.x).toAlgebra
instance : Algebra k[X] Ch.A1 := (eval₂RingHom (baseSecHom φ Ch.V) Ch.y).toAlgebra
instance : IsScalarTower k k[X] Ch.A0 :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change baseSecHom φ Ch.U r = eval₂ (baseSecHom φ Ch.U) Ch.x (Polynomial.C r)
    rw [eval₂_C]
instance : IsScalarTower k k[X] Ch.A1 :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change baseSecHom φ Ch.V r = eval₂ (baseSecHom φ Ch.V) Ch.y (Polynomial.C r)
    rw [eval₂_C]

/-- Restriction to the overlap from the first chart. -/
def ρ0 : Ch.A0 →ₐ[k] Ch.A01 where
  toRingHom := resO (X := X) inf_le_left
  commutes' r := resO_baseSec φ inf_le_left r

/-- Restriction to the overlap from the second chart. -/
def ρ1 : Ch.A1 →ₐ[k] Ch.A01 where
  toRingHom := resO (X := X) inf_le_right
  commutes' r := resO_baseSec φ inf_le_right r

lemma algebraMap_X0 : algebraMap k[X] Ch.A0 Polynomial.X = Ch.x := eval₂_X _ _
lemma algebraMap_X1 : algebraMap k[X] Ch.A1 Polynomial.X = Ch.y := eval₂_X _ _

lemma hxy : Ch.ρ0 (algebraMap k[X] Ch.A0 Polynomial.X) * Ch.ρ1 (algebraMap k[X] Ch.A1 Polynomial.X) = 1 := by
  rw [algebraMap_X0, algebraMap_X1]; exact Ch.xy

lemma loc0 : @IsLocalization.Away Γ(X, Ch.U) _ Ch.x Γ(X, Ch.U ⊓ Ch.V) _
    (resO (X := X) (inf_le_left : Ch.U ⊓ Ch.V ≤ Ch.U)).toAlgebra :=
  Ch.affU.isLocalization_of_eq_basicOpen Ch.x (homOfLE inf_le_left) Ch.infx

lemma loc1 : @IsLocalization.Away Γ(X, Ch.V) _ Ch.y Γ(X, Ch.U ⊓ Ch.V) _
    (resO (X := X) (inf_le_right : Ch.U ⊓ Ch.V ≤ Ch.V)).toAlgebra :=
  Ch.affV.isLocalization_of_eq_basicOpen Ch.y (homOfLE inf_le_right) Ch.infy

lemma hloc0 (z : Ch.A01) : ∃ (N : ℕ) (a : Ch.A0),
    Ch.ρ0 (algebraMap k[X] Ch.A0 Polynomial.X) ^ N * z = Ch.ρ0 a := by
  letI := (resO (X := X) (inf_le_left : Ch.U ⊓ Ch.V ≤ Ch.U)).toAlgebra
  haveI := Ch.loc0
  obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, h⟩ := IsLocalization.surj (S := Γ(X, Ch.U ⊓ Ch.V)) (Submonoid.powers Ch.x) z
  refine ⟨N, a, ?_⟩
  rw [algebraMap_X0, mul_comm]
  simpa [map_pow] using h

lemma hloc1 (z : Ch.A01) : ∃ (N : ℕ) (a : Ch.A1),
    Ch.ρ1 (algebraMap k[X] Ch.A1 Polynomial.X) ^ N * z = Ch.ρ1 a := by
  letI := (resO (X := X) (inf_le_right : Ch.U ⊓ Ch.V ≤ Ch.V)).toAlgebra
  haveI := Ch.loc1
  obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, h⟩ := IsLocalization.surj (S := Γ(X, Ch.U ⊓ Ch.V)) (Submonoid.powers Ch.y) z
  refine ⟨N, a, ?_⟩
  rw [algebraMap_X1, mul_comm]
  simpa [map_pow] using h

lemma inj0 [Module.IsTorsionFree k[X] Ch.A0] : Function.Injective Ch.ρ0 := by
  letI := (resO (X := X) (inf_le_left : Ch.U ⊓ Ch.V ≤ Ch.U)).toAlgebra
  haveI := Ch.loc0
  have hx : Ch.x ∈ nonZeroDivisors Γ(X, Ch.U) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    have h : (Polynomial.X : k[X]) • (show Ch.A0 from a) = 0 := by
      rw [Algebra.smul_def, algebraMap_X0, mul_comm]; exact ha
    exact (smul_eq_zero_iff_right (M := Ch.A0) (X_ne_zero (R := k))).mp h
  exact IsLocalization.injective (M := Submonoid.powers Ch.x) Γ(X, Ch.U ⊓ Ch.V)
    (Submonoid.powers_le.mpr hx)

lemma inj1 [Module.IsTorsionFree k[X] Ch.A1] : Function.Injective Ch.ρ1 := by
  letI := (resO (X := X) (inf_le_right : Ch.U ⊓ Ch.V ≤ Ch.V)).toAlgebra
  haveI := Ch.loc1
  have hy : Ch.y ∈ nonZeroDivisors Γ(X, Ch.V) := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    have h : (Polynomial.X : k[X]) • (show Ch.A1 from a) = 0 := by
      rw [Algebra.smul_def, algebraMap_X1, mul_comm]; exact ha
    exact (smul_eq_zero_iff_right (M := Ch.A1) (X_ne_zero (R := k))).mp h
  exact IsLocalization.injective (M := Submonoid.powers Ch.y) Γ(X, Ch.U ⊓ Ch.V)
    (Submonoid.powers_le.mpr hy)

variable [Module.Finite k[X] Ch.A0] [Module.IsTorsionFree k[X] Ch.A0]
  [Module.Finite k[X] Ch.A1] [Module.IsTorsionFree k[X] Ch.A1]

/-- **The `P1Cover` of the two charts** (`P1Cover.ofField`): chart bases from the PID theorem. -/
def cover : P1Cover k :=
  P1Cover.ofField Ch.ρ0 Ch.ρ1 Ch.hxy Ch.inj0 Ch.inj1 Ch.hloc0 Ch.hloc1

lemma cover_A0 : Ch.cover.A0 = Ch.A0 := rfl
lemma cover_A01 : Ch.cover.A01 = Ch.A01 := rfl

variable (L : X.Modules)

/-- **Chart sections from local frames** of `L` on `U`, `V` with transition `w` on the overlap. -/
def frameSections (tU : ModuleTrivialOn L Ch.U) (tV : ModuleTrivialOn L Ch.V) (w : Ch.A01)
    (hw : ∀ s : Γ(L, Ch.U ⊓ Ch.V),
      (show Ch.A01 from tU.e _ inf_le_left s) = w * (show Ch.A01 from tV.e _ inf_le_right s))
    (r0 : Ch.A0 →ₗ[k] Ch.A01) (r1 : Ch.A1 →ₗ[k] Ch.A01)
    (hr0 : ∀ a, r0 a = Ch.ρ0 a) (hr1 : ∀ a, r1 a = w * Ch.ρ1 a) :
    ChartSections φ L Ch.U Ch.V r0 r1 where
  a0 := frameLin φ L tU Ch.U le_rfl
  a1 := frameLin φ L tV Ch.V le_rfl
  a01 := frameLin φ L tU _ inf_le_left
  h0 s := by
    rw [hr0]; exact tU.res Ch.U _ le_rfl inf_le_left s
  h1 s := by
    rw [hr1]
    refine (hw _).trans ?_
    congr 1
    exact tV.res Ch.V _ le_rfl inf_le_right s

end SchemeP1Chart

end ArithCoh.Deligne.A06
