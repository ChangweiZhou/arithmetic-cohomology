module

public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Gate A, kernel K2: root localization and compatible signed coordinates

Local algebra kernel.  Given ring maps `f : R0 →+* S`, `b : R1 →+* S` and elements
`xi0 tau0 : R0`, `xi1 tau1 : R1`, `T : S` with

* `f xi0 = T ^ 2 * b xi1`            (root relation),
* `f tau0 * b xi1 = b tau1 * f xi0`  (cross relation),

we work in `L = Localization.Away (f xi0)` and construct the open maps
`fOpen : Localization.Away xi0 →+* L`, `bOpen : Localization.Away xi1 →+* L`, show the
signed coordinates `tau0 / xi0` and `tau1 / xi1` agree in `L`, and prove naturality
for commutative squares of coefficient data.  No division in `S` is used.
-/

@[expose] public section

namespace GateAKernels.Task2

open IsLocalization

/-- The local algebraic input data of kernel K2. -/
structure RootData (R0 R1 S : Type*) [CommRing R0] [CommRing R1] [CommRing S] where
  f : R0 →+* S
  b : R1 →+* S
  xi0 : R0
  tau0 : R0
  xi1 : R1
  tau1 : R1
  T : S
  root : f xi0 = T ^ 2 * b xi1
  cross : f tau0 * b xi1 = b tau1 * f xi0

namespace RootData

variable {R0 R1 S : Type*} [CommRing R0] [CommRing R1] [CommRing S]
variable (D : RootData R0 R1 S)

/-- The target localization `L = S[(f xi0)⁻¹]`. -/
abbrev L : Type _ := Localization.Away (D.f D.xi0)

/-- The canonical map `ell : S →+* L`. -/
abbrev ell : S →+* D.L := algebraMap S D.L

theorem isUnit_ell_f_xi0 : IsUnit (D.ell (D.f D.xi0)) :=
  IsLocalization.Away.algebraMap_isUnit (D.f D.xi0)

/-- `ell (b xi1)` is a unit, derived from the root relation `f xi0 = T^2 * b xi1`. -/
theorem isUnit_ell_b_xi1 : IsUnit (D.ell (D.b D.xi1)) := by
  have h := D.isUnit_ell_f_xi0
  have h2 : D.ell (D.f D.xi0) = D.ell (D.T ^ 2) * D.ell (D.b D.xi1) :=
    (congrArg D.ell D.root).trans (map_mul _ _ _)
  exact isUnit_of_mul_isUnit_right (h2 ▸ h)

/-- The forward open map `R0[xi0⁻¹] →+* L`. -/
noncomputable def fOpen : Localization.Away D.xi0 →+* D.L :=
  IsLocalization.Away.lift D.xi0 (g := D.ell.comp D.f) D.isUnit_ell_f_xi0

/-- The backward open map `R1[xi1⁻¹] →+* L`. -/
noncomputable def bOpen : Localization.Away D.xi1 →+* D.L :=
  IsLocalization.Away.lift D.xi1 (g := D.ell.comp D.b) D.isUnit_ell_b_xi1

@[simp] theorem fOpen_algebraMap (r : R0) :
    D.fOpen (algebraMap R0 (Localization.Away D.xi0) r) = D.ell (D.f r) :=
  IsLocalization.Away.lift_eq _ _ r

@[simp] theorem bOpen_algebraMap (r : R1) :
    D.bOpen (algebraMap R1 (Localization.Away D.xi1) r) = D.ell (D.b r) :=
  IsLocalization.Away.lift_eq _ _ r

theorem fOpen_comp_algebraMap :
    D.fOpen.comp (algebraMap R0 (Localization.Away D.xi0)) = D.ell.comp D.f :=
  RingHom.ext D.fOpen_algebraMap

theorem bOpen_comp_algebraMap :
    D.bOpen.comp (algebraMap R1 (Localization.Away D.xi1)) = D.ell.comp D.b :=
  RingHom.ext D.bOpen_algebraMap

/-- Universal property (uniqueness) of `fOpen`. -/
theorem fOpen_unique (j : Localization.Away D.xi0 →+* D.L)
    (hj : j.comp (algebraMap R0 (Localization.Away D.xi0)) = D.ell.comp D.f) :
    j = D.fOpen :=
  IsLocalization.ringHom_ext (Submonoid.powers D.xi0) (hj.trans D.fOpen_comp_algebraMap.symm)

/-- Universal property (uniqueness) of `bOpen`. -/
theorem bOpen_unique (j : Localization.Away D.xi1 →+* D.L)
    (hj : j.comp (algebraMap R1 (Localization.Away D.xi1)) = D.ell.comp D.b) :
    j = D.bOpen :=
  IsLocalization.ringHom_ext (Submonoid.powers D.xi1) (hj.trans D.bOpen_comp_algebraMap.symm)

/-- Value of `fOpen` on the inverted generator. -/
theorem fOpen_invSelf :
    D.fOpen (IsLocalization.Away.invSelf D.xi0) = ↑(D.isUnit_ell_f_xi0.unit⁻¹) := by
  apply D.isUnit_ell_f_xi0.mul_left_cancel
  rw [IsUnit.mul_val_inv, ← D.fOpen_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf,
    map_one]

/-- Value of `bOpen` on the inverted generator. -/
theorem bOpen_invSelf :
    D.bOpen (IsLocalization.Away.invSelf D.xi1) = ↑(D.isUnit_ell_b_xi1.unit⁻¹) := by
  apply D.isUnit_ell_b_xi1.mul_left_cancel
  rw [IsUnit.mul_val_inv, ← D.bOpen_algebraMap, ← map_mul, IsLocalization.Away.mul_invSelf,
    map_one]

/-- Signed coordinate `tau0 / xi0` in `R0[xi0⁻¹]`. -/
noncomputable def signed0 : Localization.Away D.xi0 :=
  algebraMap R0 _ D.tau0 * IsLocalization.Away.invSelf D.xi0

/-- Signed coordinate `tau1 / xi1` in `R1[xi1⁻¹]`. -/
noncomputable def signed1 : Localization.Away D.xi1 :=
  algebraMap R1 _ D.tau1 * IsLocalization.Away.invSelf D.xi1

theorem fOpen_signed0 :
    D.fOpen D.signed0 = D.ell (D.f D.tau0) * ↑(D.isUnit_ell_f_xi0.unit⁻¹) := by
  rw [signed0, map_mul, fOpen_algebraMap, fOpen_invSelf]

theorem bOpen_signed1 :
    D.bOpen D.signed1 = D.ell (D.b D.tau1) * ↑(D.isUnit_ell_b_xi1.unit⁻¹) := by
  rw [signed1, map_mul, bOpen_algebraMap, bOpen_invSelf]

/-- **Compatibility of signed coordinates**: `fOpen (tau0/xi0) = bOpen (tau1/xi1)` in `L`,
obtained from the cross relation by cancelling units in `L` only. -/
theorem fOpen_signed0_eq_bOpen_signed1 : D.fOpen D.signed0 = D.bOpen D.signed1 := by
  have u0 := D.isUnit_ell_f_xi0
  have u1 := D.isUnit_ell_b_xi1
  have hc : D.ell (D.f D.tau0) * D.ell (D.b D.xi1) = D.ell (D.b D.tau1) * D.ell (D.f D.xi0) := by
    rw [← map_mul, ← map_mul, D.cross]
  rw [fOpen_signed0, bOpen_signed1]
  apply u0.mul_right_cancel
  apply u1.mul_right_cancel
  calc D.ell (D.f D.tau0) * ↑(u0.unit⁻¹) * D.ell (D.f D.xi0) * D.ell (D.b D.xi1)
      = D.ell (D.f D.tau0) * D.ell (D.b D.xi1) * (↑(u0.unit⁻¹) * D.ell (D.f D.xi0)) := by ring
    _ = D.ell (D.f D.tau0) * D.ell (D.b D.xi1) := by rw [IsUnit.val_inv_mul, mul_one]
    _ = D.ell (D.b D.tau1) * D.ell (D.f D.xi0) := hc
    _ = D.ell (D.b D.tau1) * D.ell (D.f D.xi0) * (↑(u1.unit⁻¹) * D.ell (D.b D.xi1)) := by
        rw [IsUnit.val_inv_mul, mul_one]
    _ = D.ell (D.b D.tau1) * ↑(u1.unit⁻¹) * D.ell (D.f D.xi0) * D.ell (D.b D.xi1) := by ring

end RootData

/-! ## Naturality -/

/-- A morphism of K2 data: a commutative square of coefficient maps respecting
`xi`, `tau` and `T`. -/
structure RootData.Hom {R0 R1 S R0' R1' S' : Type*} [CommRing R0] [CommRing R1] [CommRing S]
    [CommRing R0'] [CommRing R1'] [CommRing S']
    (D : RootData R0 R1 S) (D' : RootData R0' R1' S') where
  p0 : R0 →+* R0'
  p1 : R1 →+* R1'
  q : S →+* S'
  comm_f : D'.f.comp p0 = q.comp D.f
  comm_b : D'.b.comp p1 = q.comp D.b
  map_xi0 : p0 D.xi0 = D'.xi0
  map_xi1 : p1 D.xi1 = D'.xi1
  map_tau0 : p0 D.tau0 = D'.tau0
  map_tau1 : p1 D.tau1 = D'.tau1
  map_T : q D.T = D'.T

namespace RootData.Hom

variable {R0 R1 S R0' R1' S' : Type*} [CommRing R0] [CommRing R1] [CommRing S]
  [CommRing R0'] [CommRing R1'] [CommRing S']
  {D : RootData R0 R1 S} {D' : RootData R0' R1' S'} (φ : D.Hom D')

theorem map_f_xi0 : φ.q (D.f D.xi0) = D'.f D'.xi0 := by
  rw [← φ.map_xi0]; exact (RingHom.congr_fun φ.comm_f D.xi0).symm

theorem map_b_xi1 : φ.q (D.b D.xi1) = D'.b D'.xi1 := by
  rw [← φ.map_xi1]; exact (RingHom.congr_fun φ.comm_b D.xi1).symm

/-- Induced map `R0[xi0⁻¹] →+* R0'[xi0'⁻¹]`. -/
noncomputable def map0 : Localization.Away D.xi0 →+* Localization.Away D'.xi0 :=
  IsLocalization.Away.lift D.xi0 (g := (algebraMap R0' (Localization.Away D'.xi0)).comp φ.p0)
    (by rw [RingHom.comp_apply, φ.map_xi0]; exact IsLocalization.Away.algebraMap_isUnit _)

/-- Induced map `R1[xi1⁻¹] →+* R1'[xi1'⁻¹]`. -/
noncomputable def map1 : Localization.Away D.xi1 →+* Localization.Away D'.xi1 :=
  IsLocalization.Away.lift D.xi1 (g := (algebraMap R1' (Localization.Away D'.xi1)).comp φ.p1)
    (by rw [RingHom.comp_apply, φ.map_xi1]; exact IsLocalization.Away.algebraMap_isUnit _)

/-- Induced map `L →+* L'`. -/
noncomputable def mapL : D.L →+* D'.L :=
  IsLocalization.Away.lift (D.f D.xi0) (g := D'.ell.comp φ.q)
    (by rw [RingHom.comp_apply, φ.map_f_xi0]; exact D'.isUnit_ell_f_xi0)

@[simp] theorem map0_algebraMap (r : R0) :
    φ.map0 (algebraMap R0 _ r) = algebraMap R0' _ (φ.p0 r) :=
  IsLocalization.Away.lift_eq _ _ r

@[simp] theorem map1_algebraMap (r : R1) :
    φ.map1 (algebraMap R1 _ r) = algebraMap R1' _ (φ.p1 r) :=
  IsLocalization.Away.lift_eq _ _ r

@[simp] theorem mapL_ell (s : S) : φ.mapL (D.ell s) = D'.ell (φ.q s) :=
  IsLocalization.Away.lift_eq _ _ s

/-- Naturality of `fOpen`, by localization extensionality. -/
theorem mapL_comp_fOpen : φ.mapL.comp D.fOpen = D'.fOpen.comp φ.map0 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers D.xi0)
  ext r
  simp only [RingHom.comp_apply, RootData.fOpen_algebraMap, mapL_ell, map0_algebraMap]
  rw [← RingHom.comp_apply D'.f, φ.comm_f, RingHom.comp_apply]

/-- Naturality of `bOpen`, by localization extensionality. -/
theorem mapL_comp_bOpen : φ.mapL.comp D.bOpen = D'.bOpen.comp φ.map1 := by
  apply IsLocalization.ringHom_ext (Submonoid.powers D.xi1)
  ext r
  simp only [RingHom.comp_apply, RootData.bOpen_algebraMap, mapL_ell, map1_algebraMap]
  rw [← RingHom.comp_apply D'.b, φ.comm_b, RingHom.comp_apply]

theorem map0_invSelf :
    φ.map0 (IsLocalization.Away.invSelf D.xi0) = IsLocalization.Away.invSelf D'.xi0 := by
  have hu : IsUnit (algebraMap R0' (Localization.Away D'.xi0) D'.xi0) :=
    IsLocalization.Away.algebraMap_isUnit _
  apply hu.mul_left_cancel
  have h : algebraMap R0' (Localization.Away D'.xi0) D'.xi0 =
      φ.map0 (algebraMap R0 _ D.xi0) := by rw [map0_algebraMap, φ.map_xi0]
  rw [IsLocalization.Away.mul_invSelf, h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

theorem map1_invSelf :
    φ.map1 (IsLocalization.Away.invSelf D.xi1) = IsLocalization.Away.invSelf D'.xi1 := by
  have hu : IsUnit (algebraMap R1' (Localization.Away D'.xi1) D'.xi1) :=
    IsLocalization.Away.algebraMap_isUnit _
  apply hu.mul_left_cancel
  have h : algebraMap R1' (Localization.Away D'.xi1) D'.xi1 =
      φ.map1 (algebraMap R1 _ D.xi1) := by rw [map1_algebraMap, φ.map_xi1]
  rw [IsLocalization.Away.mul_invSelf, h, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]

/-- Signed coordinates are natural. -/
theorem map0_signed0 : φ.map0 D.signed0 = D'.signed0 := by
  rw [RootData.signed0, RootData.signed0, map_mul, map0_algebraMap, map0_invSelf, φ.map_tau0]

theorem map1_signed1 : φ.map1 D.signed1 = D'.signed1 := by
  rw [RootData.signed1, RootData.signed1, map_mul, map1_algebraMap, map1_invSelf, φ.map_tau1]

/-- Naturality of the common signed coordinate in `L`. -/
theorem mapL_fOpen_signed0 : φ.mapL (D.fOpen D.signed0) = D'.fOpen D'.signed0 := by
  rw [← RingHom.comp_apply, mapL_comp_fOpen, RingHom.comp_apply, map0_signed0]

end RootData.Hom

end GateAKernels.Task2

namespace GateAKernels.Task2

/-- Unbundled headline statement of the first milestone. -/
theorem signed_compat {R0 R1 S : Type*} [CommRing R0] [CommRing R1] [CommRing S]
    (f : R0 →+* S) (b : R1 →+* S) (xi0 tau0 : R0) (xi1 tau1 : R1) (T : S)
    (root : f xi0 = T ^ 2 * b xi1) (cross : f tau0 * b xi1 = b tau1 * f xi0) :
    IsUnit (algebraMap S (Localization.Away (f xi0)) (b xi1)) ∧
      (RootData.mk f b xi0 tau0 xi1 tau1 T root cross).fOpen
          (RootData.mk f b xi0 tau0 xi1 tau1 T root cross).signed0 =
        (RootData.mk f b xi0 tau0 xi1 tau1 T root cross).bOpen
          (RootData.mk f b xi0 tau0 xi1 tau1 T root cross).signed1 :=
  ⟨RootData.isUnit_ell_b_xi1 (RootData.mk f b xi0 tau0 xi1 tau1 T root cross),
    RootData.fOpen_signed0_eq_bOpen_signed1 _⟩

end GateAKernels.Task2
