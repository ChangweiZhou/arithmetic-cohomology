import GateASourceConstTower
import ActualThetaKummerSourceTypes

/-!
# Gate A, obligation 1: the cyclotomic/Kummer marking of the level constants inside `PadicAlgCl`

`GateASourceConstants` builds the level constants `O_{K_N}`, `K_N = K(μ_N(Ω), q_N)`, for ANY
algebraically closed `Ω` over `K`. The retained source coefficients of `E` are
`Mu h27 D w N = rootsOfUnity N (PadicAlgCl p)` with the field-Galois action `galoisMu` of
`GK h27 D w = Gal(PadicAlgCl p / localField)`, where `localField` is the image of the ORIGINAL
completion `K_v` under the ORIGINAL embedding `completionEmbedding`. Since
`PadicAlgCl p = AlgebraicClosure ℚ_[p]` is definitionally algebraically closed, no comparison
`AlgebraicClosure K_v ≃ PadicAlgCl p` is needed: this module takes `Ω := PadicAlgCl p` itself,
with `K_v → Ω` the ORIGINAL `completionEmbedding`, and the q-root chain through the SELECTED
correlated root `z` (not the auxiliary `qrootOf`).

Generic part (any `σ ∈ Aut_K(Ω)`):
* `muO`, `muO_surjective`: `μ_N(Ω)` is EXACTLY the group of `N`-th roots of unity of `O_{K_N}`;
* `galois_mem_Kfield`, `galoisO`: `σ` preserves `K_N` and `O_{K_N}`; `galoisO` is functorial
  (`galoisO_mul`, `galoisO_one`) and fixes `A`;
* `kum`: the Kummer character `σ ↦ σ(q_N)/q_N ∈ μ_N`, with `galoisO_qElt`
  (`σ q_N = kum(σ) q_N`), the cocycle law `kum_mul`, level compatibility `kumVal_compat` and
  triviality at the level of the prescribed root (`kumVal_at`).

Actual part (universe `0`, as on the arithmetic route; `Ω = PadicAlgCl p`, original embedding, selected root `z`):
* `zInt`, `zInt_pow`: the selected root is an integer with `z^{2ℓ} = q` (original Tate parameter);
* `markedTower`: the constant tower through `z`; `markedTower_q_twoEll_val`: its level-`2ℓ` node
  parameter is `completionEmbedding z`; `markedLevelOneIso`: level one is the cusp root cover over
  the original `(O_{K_v}, m_v, q)`;
* `toKAut`: `GK h27 D w → Aut_{K_v}(Ω)`, which is a homomorphism (`toKAut_mul`);
* `galoisRoot_eq_galoisMu`: on `μ_N` the action is EXACTLY the retained `galoisMu`;
* `kumMu`, `kumMu_cocycle`: the Kummer character in `Mu h27 D w N`, with the SAME cocycle
  convention as `ContinuousMuCocycle`/`CoverMuCocycle`; `kumMu_twoEll`: trivial at level `2ℓ`
  (the marking by `z`); `norm_galois`: the action is isometric for the spectral norm.

SCOPE: constants/coefficients only. No action of the original tempered `H` on covers, no
comparison, no `CompatibleCoverEtaSystem` and no `JointNativeAt` is constructed here.
-/

noncomputable section

universe u

namespace Iut.SourceFaithful.GateAMarking

open GateASourceConstants

/-! ### Generic: roots of unity, Galois action and Kummer character on `O_{K_N}` -/

section Generic

variable {A K Ω : Type u} [CommRing A] [Field K] [Algebra A K] [Field Ω] [IsAlgClosed Ω]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] (p : A) (m : ℕ)

omit [IsAlgClosed Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [Algebra A K] in
theorem rootVal_pow {N : ℕ} (ζ : rootsOfUnity N Ω) : ((ζ : Ωˣ) : Ω) ^ N = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp ζ.2, Units.val_one]

/-- An `N`-th root of unity of `Ω` as an element of `O_{K_N}` (no choice). -/
def muO {N : ℕ} (hN : 0 < N) (ζ : rootsOfUnity N Ω) : Oring A K (rts p m Ω) N :=
  unitO (A := A) (K := K) (rts p m Ω) hN ((ζ : Ωˣ) : Ω) (rootVal_pow ζ)

@[simp] theorem val_muO {N : ℕ} (hN : 0 < N) (ζ : rootsOfUnity N Ω) :
    val (muO (K := K) p m hN ζ) = ((ζ : Ωˣ) : Ω) := rfl

theorem muO_pow {N : ℕ} (hN : 0 < N) (ζ : rootsOfUnity N Ω) :
    muO (K := K) p m hN ζ ^ N = 1 :=
  val_injective (by rw [val_pow, val_muO, rootVal_pow, val_one])

theorem muO_injective {N : ℕ} (hN : 0 < N) :
    Function.Injective (muO (K := K) (A := A) p m hN : rootsOfUnity N Ω → _) := by
  intro ζ η h
  have h' := congrArg val h
  exact Subtype.ext (Units.ext h')

/-- **`μ_N(Ω)` is exactly the group of `N`-th roots of unity of `O_{K_N}`.** -/
theorem muO_surjective {N : ℕ} (hN : 0 < N) (x : Oring A K (rts p m Ω) N) (hx : x ^ N = 1) :
    ∃ ζ : rootsOfUnity N Ω, muO (K := K) p m hN ζ = x := by
  have hv : val x ^ N = 1 := by rw [← val_pow, hx, val_one]
  have h0 : val x ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.pos_iff_ne_zero.mp hN)] at hv
    exact zero_ne_one hv
  refine ⟨⟨Units.mk0 (val x) h0, (mem_rootsOfUnity _ _).mpr (Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, hv, Units.val_one]))⟩, val_injective ?_⟩
  rfl

theorem rts_pow {N : ℕ} (hN : 0 < N) : rts p m Ω N ^ N = algebraMap A Ω p ^ m :=
  qroot_pow _ m hN

theorem rts_ne_zero (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) : rts p m Ω N ≠ 0 := by
  intro h
  have := rts_pow (Ω := Ω) p m hN
  rw [h, zero_pow (Nat.pos_iff_ne_zero.mp hN)] at this
  exact hp (pow_eq_zero_iff (n := m) (by
    rintro rfl
    simp at this) |>.mp this.symm)

variable (σ : Ω ≃ₐ[K] Ω)

omit [IsAlgClosed Ω] in
theorem galois_algebraMap (a : A) : σ (algebraMap A Ω a) = algebraMap A Ω a := by
  rw [IsScalarTower.algebraMap_apply A K Ω, σ.commutes]

theorem galois_rts_pow {N : ℕ} (hN : 0 < N) :
    σ (rts p m Ω N) ^ N = rts p m Ω N ^ N := by
  rw [← map_pow, rts_pow p m hN, map_pow, galois_algebraMap]

/-- The Kummer value `σ(q_N)/q_N`. -/
def kumVal (N : ℕ) : Ω := σ (rts p m Ω N) / rts p m Ω N

theorem kumVal_pow (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    kumVal p m σ N ^ N = 1 := by
  rw [kumVal, div_pow, galois_rts_pow p m σ hN,
    div_self (pow_ne_zero _ (rts_ne_zero p m hp hN))]

omit [Algebra A K] [IsScalarTower A K Ω] in
theorem galois_rts (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    σ (rts p m Ω N) = kumVal p m σ N * rts p m Ω N := by
  rw [kumVal, div_mul_cancel₀ _ (rts_ne_zero p m hp hN)]

theorem kumVal_ne_zero (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) : kumVal p m σ N ≠ 0 := by
  intro h
  have := kumVal_pow p m σ hp hN
  rw [h, zero_pow (Nat.pos_iff_ne_zero.mp hN)] at this
  exact zero_ne_one this

/-- **The Kummer character** `σ ↦ σ(q_N)/q_N ∈ μ_N(Ω)`. -/
def kum (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) : rootsOfUnity N Ω :=
  ⟨Units.mk0 (kumVal p m σ N) (kumVal_ne_zero p m σ hp hN), (mem_rootsOfUnity _ _).mpr (Units.ext (by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, kumVal_pow p m σ hp hN, Units.val_one]))⟩

@[simp] theorem kum_val (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    ((kum p m σ hp hN : Ωˣ) : Ω) = kumVal p m σ N := rfl

omit [Algebra A K] [IsScalarTower A K Ω] in
/-- **Level compatibility of the Kummer values**: `kum_M^{M/N} = kum_N` for `N ∣ M`. -/
theorem kumVal_compat {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) :
    kumVal p m σ M ^ (M / N) = kumVal p m σ N := by
  rw [kumVal, kumVal, div_pow, ← map_pow, qroot_compat _ m hN h hM]

/-- **Marking**: at the level `m` of the prescribed root, the Kummer value is trivial. -/
theorem kumVal_at (hp : algebraMap A Ω p ≠ 0) (hm : 0 < m) : kumVal p m σ m = 1 := by
  rw [kumVal, rts, qroot_at _ hm, galois_algebraMap, div_self hp]

/-- The action of `σ` on `μ_N(Ω)`. -/
def galoisRoot {N : ℕ} (ζ : rootsOfUnity N Ω) : rootsOfUnity N Ω :=
  ⟨Units.map σ.toAlgHom.toRingHom.toMonoidHom ζ, by
    rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity _ _).mp ζ.2, map_one]⟩

omit [IsAlgClosed Ω] in
@[simp] theorem galoisRoot_val {N : ℕ} (ζ : rootsOfUnity N Ω) :
    ((galoisRoot σ ζ : Ωˣ) : Ω) = σ ((ζ : Ωˣ) : Ω) := rfl

/-- **Cocycle law of the Kummer character**: `kum(στ) = σ(kum τ) · kum σ`. -/
theorem kum_mul (τ : Ω ≃ₐ[K] Ω) (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    kum p m (σ * τ) hp hN = galoisRoot σ (kum p m τ hp hN) * kum p m σ hp hN := by
  apply Subtype.ext
  apply Units.ext
  change kumVal p m (σ * τ) N = σ (kumVal p m τ N) * kumVal p m σ N
  rw [kumVal, AlgEquiv.mul_apply, galois_rts p m τ hp hN, map_mul, mul_div_assoc]
  rfl

/-! #### `σ` preserves `K_N` and `O_{K_N}` -/

theorem galois_mem_Kfield (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) {x : Ω}
    (hx : x ∈ Kfield K (rts p m Ω) N) : σ x ∈ Kfield K (rts p m Ω) N := by
  have hle : (Kfield K (rts p m Ω) N).map σ.toAlgHom ≤ Kfield K (rts p m Ω) N := by
    rw [Kfield, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨s, hs, rfl⟩
    rcases hs with rfl | hs
    · change σ (rts p m Ω N) ∈ _
      rw [galois_rts p m σ hp hN]
      exact mul_mem (rootUnit_mem_Kfield _ (kumVal_pow p m σ hp hN)) (root_mem_Kfield _ N)
    · apply rootUnit_mem_Kfield
      change σ s ^ N = 1
      rw [← map_pow, show s ^ N = 1 from hs, map_one]
  exact hle ⟨x, hx, rfl⟩

omit [IsAlgClosed Ω] in
theorem galois_isIntegral {F : IntermediateField K Ω} (x : integralClosure A F) :
    IsIntegral A (σ (val x)) := by
  have h1 : IsIntegral A (val x) := x.2.map (F.val.restrictScalars A)
  exact h1.map ((σ.toAlgHom).restrictScalars A)

/-- **The Galois action on `O_{K_N}`.** -/
def galoisO (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    Oring A K (rts p m Ω) N →+* Oring A K (rts p m Ω) N where
  toFun x := ⟨⟨σ (val x), galois_mem_Kfield p m σ hp hN (x : Kfield K (rts p m Ω) N).2⟩, by
    refine (isIntegral_algHom_iff ((Kfield K (rts p m Ω) N).val.restrictScalars A)
      Subtype.val_injective).mp ?_
    exact galois_isIntegral σ x⟩
  map_one' := val_injective (map_one σ)
  map_mul' x y := val_injective (map_mul σ (val x) (val y))
  map_zero' := val_injective (map_zero σ)
  map_add' x y := val_injective (map_add σ (val x) (val y))

@[simp] theorem val_galoisO (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N)
    (x : Oring A K (rts p m Ω) N) : val (galoisO p m σ hp hN x) = σ (val x) := rfl

theorem galoisO_mul (τ : Ω ≃ₐ[K] Ω) (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    galoisO p m (σ * τ) hp hN = (galoisO p m σ hp hN).comp (galoisO p m τ hp hN) :=
  RingHom.ext fun x => val_injective (show σ (τ (val x)) = σ (τ (val x)) from rfl)

theorem galoisO_one (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    galoisO p m (1 : Ω ≃ₐ[K] Ω) hp hN = RingHom.id (Oring A K (rts p m Ω) N) :=
  RingHom.ext fun x => val_injective (show val x = val x from rfl)

theorem galoisO_algebraMap (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) (a : A) :
    galoisO p m σ hp hN (algebraMap A (Oring A K (rts p m Ω) N) a) =
      algebraMap A (Oring A K (rts p m Ω) N) a :=
  val_injective (galois_algebraMap σ a)

/-- **`σ q_N = kum(σ) · q_N`** in `O_{K_N}`. -/
theorem galoisO_qElt (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    galoisO p m σ hp hN (qElt K p m hN) = muO (K := K) p m hN (kum p m σ hp hN) * qElt K p m hN :=
  val_injective (by
    rw [val_galoisO, val_mul, val_muO, kum_val, val_qElt]
    exact galois_rts p m σ hp hN)

/-- **The constants action is semilinear, not `O_{K_N}`-linear**: `σ` fixes `q_N` exactly when its
Kummer character is trivial at level `N`. -/
theorem galoisO_qElt_eq_iff (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) :
    galoisO p m σ hp hN (qElt K p m hN) = qElt K p m hN ↔ kum p m σ hp hN = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    apply Units.ext
    have h' := congrArg val h
    rw [val_galoisO, val_qElt] at h'
    change kumVal p m σ N = 1
    rw [kumVal, h', div_self (rts_ne_zero p m hp hN)]
  · intro h
    have h1 : muO (K := K) p m hN (1 : rootsOfUnity N Ω) = 1 :=
      val_injective (by rw [val_muO, val_one]; rfl)
    rw [galoisO_qElt, h, h1, one_mul]

/-- On roots of unity `galoisO` is the field action. -/
theorem galoisO_muO (hp : algebraMap A Ω p ≠ 0) {N : ℕ} (hN : 0 < N) (ζ : rootsOfUnity N Ω) :
    galoisO p m σ hp hN (muO (K := K) p m hN ζ) = muO (K := K) p m hN (galoisRoot σ ζ) := rfl

end Generic

/-! ### The actual data: `Ω = PadicAlgCl p`, the original embedding, the selected root `z` -/

section Actual

open NumberField ActualNativeTateBase ActualOriginalTateChain ActualHolomorphicPrimeStrip
  ActualThetaKummerSourceTypes ActualInitialThetaGaussianPilot ActualLocalFieldRealization
  GateASourceConstTower GateASourceConstTower.Actual

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (htwo : Iut.TwoTorsionRational D)
  (hb : Iut.IsBadK D (D.V.sectFin w)) (z : rootFiber D htwo (D.V.sectFin w))

/-- The original completion `K_v` at the selected place. -/
abbrev Kv : Type := Iut.completionAt D.Kt (D.V.sectFin w)

/-- Its original integers. -/
abbrev Av : Type := Integers D (D.V.sectFin w)

/-- The retained coefficient field `PadicAlgCl p` (definitionally algebraically closed). -/
abbrev Ωp : Type := PadicAlgCl (ActualNonarchPrimeStrip.prime D w)

/-- The `ℚ_p`-structure of `K_v` used by the ORIGINAL `completionEmbedding`. -/
local instance padicKv : Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (Kv h27 D w) :=
  Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- The ORIGINAL embedding `K_v → PadicAlgCl p` (the one defining `localField` and `GK`). -/
def emb : Kv h27 D w →+* Ωp h27 D w :=
  (completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).toRingHom

/-- `PadicAlgCl p` as a `K_v`-algebra through the original embedding. -/
abbrev algKΩ : Algebra (Kv h27 D w) (Ωp h27 D w) := (emb h27 D w).toAlgebra

attribute [local instance] algKΩ

theorem algebraMap_Kv (x : Kv h27 D w) : algebraMap (Kv h27 D w) (Ωp h27 D w) x = emb h27 D w x :=
  rfl

/-- `PadicAlgCl p` as an `O_{K_v}`-algebra. -/
abbrev algAΩ : Algebra (Av h27 D w) (Ωp h27 D w) :=
  ((algebraMap (Kv h27 D w) (Ωp h27 D w)).comp (algebraMap (Av h27 D w) (Kv h27 D w))).toAlgebra

attribute [local instance] algAΩ

instance towerAKΩ : IsScalarTower (Av h27 D w) (Kv h27 D w) (Ωp h27 D w) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-! #### The selected root `z` as an integer -/

theorem z_pow : ((z.val : Kv h27 D w)) ^ (2 * D.ℓ) = ((D.tate.S _ hb).t.q : Kv h27 D w) :=
  rootFiber_tate D htwo hb z.2

include hb in
theorem norm_z_le_one : ‖(z.val : Kv h27 D w)‖ ≤ 1 := by
  by_contra h
  push Not at h
  have h1 : 1 < ‖(z.val : Kv h27 D w)‖ ^ (2 * D.ℓ) := one_lt_pow₀ h (twoEll_pos D).ne'
  rw [← norm_pow, z_pow h27 D w htwo hb z] at h1
  exact absurd (D.tate.S _ hb).t.norm_lt_one (not_lt.mpr h1.le)

/-- **The selected correlated root `z` as an integer of `K_v`.** -/
def zInt : Av h27 D w :=
  ⟨(z.val : Kv h27 D w), (mem_integers_iff D _ _).mpr (norm_z_le_one h27 D w htwo hb z)⟩

theorem zInt_pow : zInt h27 D w htwo hb z ^ (2 * D.ℓ) = tateParameter D _ hb :=
  Subtype.ext (z_pow h27 D w htwo hb z)

theorem zInt_pow_mem : zInt h27 D w htwo hb z ^ (2 * D.ℓ) ∈ maximalIdeal D (D.V.sectFin w) := by
  rw [zInt_pow]; exact tateParameter_mem D _ hb

theorem zInt_mem : zInt h27 D w htwo hb z ∈ maximalIdeal D (D.V.sectFin w) :=
  (IsLocalRing.maximalIdeal.isMaximal _).isPrime.mem_of_pow_mem _ (zInt_pow_mem h27 D w htwo hb z)

theorem algebraMap_zInt :
    algebraMap (Av h27 D w) (Ωp h27 D w) (zInt h27 D w htwo hb z) = emb h27 D w (z.val : Kv h27 D w) :=
  rfl

theorem algebraMap_zInt_ne_zero :
    algebraMap (Av h27 D w) (Ωp h27 D w) (zInt h27 D w htwo hb z) ≠ 0 := by
  rw [algebraMap_zInt]
  exact (map_ne_zero _).mpr z.val.ne_zero

instance algebraicKΩ : Algebra.IsAlgebraic (Kv h27 D w) (Ωp h27 D w) := by
  haveI : IsScalarTower ℚ_[ActualNonarchPrimeStrip.prime D w] (Kv h27 D w) (Ωp h27 D w) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      ((completionEmbedding (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)).commutes x).symm
  exact Algebra.IsAlgebraic.tower_top (K := ℚ_[ActualNonarchPrimeStrip.prime D w]) (Kv h27 D w)

/-! #### The constant tower through the selected root, inside `PadicAlgCl p` -/

/-- **The marked constant tower**: `O_{K_N}`, `K_N = K_v(μ_N, q^{1/N}) ⊆ PadicAlgCl p`, through the
original embedding, with `q^{1/N}` the compatible system through the SELECTED root `z`. -/
def markedTower : GateALevelRootCover.ConstTower.{0} :=
  srcTower (Av h27 D w) (Kv h27 D w) (Ωp h27 D w) (maximalIdeal D (D.V.sectFin w))
    (zInt h27 D w htwo hb z) (2 * D.ℓ) (zInt_pow_mem h27 D w htwo hb z)

/-- At level `2ℓ` the node parameter is the selected root `z` (through the original embedding). -/
theorem markedTower_q_twoEll_val :
    val (qElt (Kv h27 D w) (zInt h27 D w htwo hb z) (2 * D.ℓ) (twoEll_pos D) :
        Oring (Av h27 D w) (Kv h27 D w) (rts (zInt h27 D w htwo hb z) (2 * D.ℓ) (Ωp h27 D w))
          (2 * D.ℓ)) = emb h27 D w (z.val : Kv h27 D w) := by
  rw [val_qElt, rts, qroot_at _ (twoEll_pos D)]
  rfl

/-- At level one, under `O_{K_v} ≃ O_{K_1}`, the node parameter is the original Tate parameter. -/
theorem markedTower_q_one :
    oneEquiv (K := Kv h27 D w) (Ω := Ωp h27 D w) (zInt h27 D w htwo hb z) (2 * D.ℓ)
        (tateParameter D _ hb) = (markedTower h27 D w htwo hb z).q 1 := by
  rw [← zInt_pow h27 D w htwo hb z]; exact oneEquiv_q _ _

/-- **Level-one marking**: the level-one cover of the marked tower is the cusp root cover over the
ORIGINAL `(O_{K_v}, m_v, q)`. -/
def markedLevelOneIso :
    ((markedTower h27 D w htwo hb z).towerCover 1).toLocallyRingedSpace ≅
      (GateARootChainCuspCoeff.cuspRootChainCover (Av h27 D w) (maximalIdeal D (D.V.sectFin w))
        (tateParameter D _ hb) (maximalIdeal D (D.V.sectFin w)).fg_of_isNoetherianRing
        (tateParameter_mem D _ hb) (1 : ℕ+).pos).toLocallyRingedSpace :=
  srcLevelOneIso _ _ _ _ _ _ _ (maximalIdeal_isRadical D _) _ (zInt_pow h27 D w htwo hb z)
    (tateParameter_mem D _ hb)

/-! #### The retained Galois group acts `K_v`-linearly; the action on `μ_N` is `galoisMu` -/

theorem galois_emb (σ : GK h27 D w) (x : Kv h27 D w) :
    galoisAction h27 D w σ (emb h27 D w x) = emb h27 D w x :=
  (galoisAction h27 D w σ).commutes
    (ActualLocalFieldRealization.completionImageEquiv
      (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w) x)

/-- **The retained Galois element as a `K_v`-automorphism of `PadicAlgCl p`.** -/
def toKAut (σ : GK h27 D w) : Ωp h27 D w ≃ₐ[Kv h27 D w] Ωp h27 D w :=
  { (galoisAction h27 D w σ).toRingEquiv with
    commutes' := galois_emb h27 D w σ }

theorem toKAut_apply (σ : GK h27 D w) (x : Ωp h27 D w) :
    toKAut h27 D w σ x = galoisAction h27 D w σ x := rfl

theorem toKAut_mul (σ τ : GK h27 D w) :
    toKAut h27 D w (σ * τ) = toKAut h27 D w σ * toKAut h27 D w τ := AlgEquiv.ext fun _ => rfl

theorem toKAut_one : toKAut h27 D w 1 = 1 := AlgEquiv.ext fun _ => rfl

/-- **On `μ_N` the action is EXACTLY the retained `galoisMu`.** -/
theorem galoisRoot_eq_galoisMu (N : ℕ) (σ : GK h27 D w) (ζ : Mu h27 D w N) :
    galoisRoot (toKAut h27 D w σ) ζ = galoisMu h27 D w N σ ζ := rfl

/-- The action is an isometry for the spectral norm of `PadicAlgCl p`. -/
theorem norm_galois (σ : GK h27 D w) (x : Ωp h27 D w) :
    ‖galoisAction h27 D w σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv
    ((galoisAction h27 D w σ).restrictScalars ℚ_[ActualNonarchPrimeStrip.prime D w]) x).symm

/-! #### The Kummer character of the selected root chain, in the retained `Mu` -/

/-- **The Kummer character `σ ↦ σ(q_N)/q_N` in the retained `Mu h27 D w N`.** -/
def kumMu {N : ℕ} (hN : 0 < N) (σ : GK h27 D w) : Mu h27 D w N :=
  kum _ (2 * D.ℓ) (toKAut h27 D w σ) (algebraMap_zInt_ne_zero h27 D w htwo hb z) hN

/-- **Cocycle law, in the convention of `ContinuousMuCocycle`/`CoverMuCocycle`.** -/
theorem kumMu_cocycle {N : ℕ} (hN : 0 < N) (σ τ : GK h27 D w) :
    kumMu h27 D w htwo hb z hN (σ * τ) =
      galoisMu h27 D w N σ (kumMu h27 D w htwo hb z hN τ) * kumMu h27 D w htwo hb z hN σ := by
  rw [kumMu, toKAut_mul, kum_mul, ← galoisRoot_eq_galoisMu]
  rfl

/-- **Level compatibility** of the Kummer character (as values in `PadicAlgCl p`). -/
theorem kumMu_compat {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) (σ : GK h27 D w) :
    (((kumMu h27 D w htwo hb z hM σ : Mu h27 D w M) : (Ωp h27 D w)ˣ) : Ωp h27 D w) ^ (M / N) =
      (((kumMu h27 D w htwo hb z hN σ : Mu h27 D w N) : (Ωp h27 D w)ˣ) : Ωp h27 D w) :=
  kumVal_compat _ _ _ hN h hM

/-- **The marking by the selected root**: at level `2ℓ` the Kummer character is trivial, because
`q^{1/2ℓ}` IS the selected `z ∈ K_v`. -/
theorem kumMu_twoEll (σ : GK h27 D w) : kumMu h27 D w htwo hb z (twoEll_pos D) σ = 1 := by
  apply Subtype.ext
  apply Units.ext
  exact kumVal_at _ _ _ (algebraMap_zInt_ne_zero h27 D w htwo hb z) (twoEll_pos D)

/-- The Galois action on the marked constants `O_{K_N}`, with `σ q_N = kum(σ) q_N`. -/
theorem marked_galoisO_qElt {N : ℕ} (hN : 0 < N) (σ : GK h27 D w) :
    galoisO _ _ (toKAut h27 D w σ) (algebraMap_zInt_ne_zero h27 D w htwo hb z) hN
        (qElt (Kv h27 D w) (zInt h27 D w htwo hb z) (2 * D.ℓ) hN :
          Oring (Av h27 D w) (Kv h27 D w) (rts (zInt h27 D w htwo hb z) (2 * D.ℓ) (Ωp h27 D w)) N) =
      muO (K := Kv h27 D w) _ _ hN (kumMu h27 D w htwo hb z hN σ) *
        qElt (Kv h27 D w) (zInt h27 D w htwo hb z) (2 * D.ℓ) hN :=
  galoisO_qElt _ _ _ _ hN

end Actual

end Iut.SourceFaithful.GateAMarking

#print axioms Iut.SourceFaithful.GateAMarking.muO_surjective
#print axioms Iut.SourceFaithful.GateAMarking.galoisO_qElt
#print axioms Iut.SourceFaithful.GateAMarking.markedLevelOneIso
#print axioms Iut.SourceFaithful.GateAMarking.kumMu_cocycle
#print axioms Iut.SourceFaithful.GateAMarking.kumMu_twoEll
#print axioms Iut.SourceFaithful.GateAMarking.norm_galois
