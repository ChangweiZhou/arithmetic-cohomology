module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Gate A original-identification kernels (local leaves only)

Two small, self-contained algebraic leaves.

* Task I(1): normalization transport.  For an `A`-algebra map `φ : L → F` and a ring `B`
  integrally closed in `F`, `φ` restricts to a unique `A`-algebra map
  `integralClosure A L → B`.  We also prove the exact value equation, uniqueness, and
  compatibility with a given semilinear pair `(σ on L, τ on B)`.  The existence of such a pair
  is not proved here.
* Task II: unit-twist frame comparison.  For a cover with chart rings `O i`, overlap rings
  `P i j` and restriction maps, the coefficient families of a unit twist by cocycle `c`
  satisfy `res_L (s i) = c i j * res_R (s j)` (`s_i = c(i,j) s_j`).  Local frame maps
  `s_i ↦ h_i s_i` glue exactly when `res_L h_i * c i j = d i j * res_R h_j`, and the
  frame-fixing comparison (`h_i = 1`) is well defined exactly when `c = d` on every
  overlap.  The Laurent transition identities `φ(T_n^2) = (T_m^2)^k` (both orientations) and
  the exponent coherence `(c^k₁)^k₂ = c^(k₁*k₂)` are also included.

None of this constructs the original rings, the marked embedding, the source model, the
sheaves themselves, or any claim about E/hJoint.
-/

@[expose] public section

namespace GateAKernels.OrigIdent

/-! ## Task I(1): normalization transport -/

section Transport

variable {A L F B : Type*} [CommRing A] [CommRing L] [CommRing F] [CommRing B]
  [Algebra A L] [Algebra A F] [Algebra A B] [Algebra B F] [IsScalarTower A B F]
  [IsIntegrallyClosedIn B F]

/-- The image of an element of the integral closure lies in `B`. -/
theorem exists_mem_of_integral (φ : L →ₐ[A] F) (r : integralClosure A L) :
    ∃ b : B, algebraMap B F b = φ r := by
  have h1 : IsIntegral A (φ r) := r.2.map φ
  exact IsIntegrallyClosedIn.isIntegral_iff.mp (h1.tower_top (A := B))

theorem algebraMap_injective' : Function.Injective (algebraMap B F) :=
  (isIntegrallyClosedIn_iff.mp ‹IsIntegrallyClosedIn B F›).1

/-- The normalization transport `integralClosure A L →ₐ[A] B`. -/
noncomputable def transport (φ : L →ₐ[A] F) : integralClosure A L →ₐ[A] B :=
  ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom A B F)
      (algebraMap_injective' (B := B) (F := F))).symm.toAlgHom).comp
    ((φ.comp (integralClosure A L).val).codRestrict
      (IsScalarTower.toAlgHom A B F).range (fun r => by
        obtain ⟨b, hb⟩ := exists_mem_of_integral (B := B) φ r
        exact ⟨b, hb⟩))

/-- Exact value equation: `ι_B (transport φ r) = φ r`. -/
@[simp] theorem algebraMap_transport (φ : L →ₐ[A] F) (r : integralClosure A L) :
    algebraMap B F (transport (B := B) φ r) = φ r := by
  have := AlgEquiv.ofInjective_apply (IsScalarTower.toAlgHom A B F)
    (algebraMap_injective' (B := B) (F := F))
    ((AlgEquiv.ofInjective (IsScalarTower.toAlgHom A B F)
      (algebraMap_injective' (B := B) (F := F))).symm
      ((φ.comp (integralClosure A L).val).codRestrict
        (IsScalarTower.toAlgHom A B F).range (fun r => by
          obtain ⟨b, hb⟩ := exists_mem_of_integral (B := B) φ r
          exact ⟨b, hb⟩) r))
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

/-- Uniqueness: any map `R → B` over `φ` (as a plain ring map) equals the transport. -/
theorem transport_unique (φ : L →ₐ[A] F) (g : integralClosure A L →+* B)
    (hg : ∀ r, algebraMap B F (g r) = φ r) (r : integralClosure A L) :
    g r = transport (B := B) φ r :=
  algebraMap_injective' (B := B) (F := F) (by rw [hg, algebraMap_transport])

/-- Base compatibility, for the record. -/
theorem transport_algebraMap (φ : L →ₐ[A] F) (a : A) :
    transport (B := B) φ (algebraMap A (integralClosure A L) a) = algebraMap A B a :=
  (transport φ).commutes a

/-- An `A`-algebra endomorphism of `L` preserves the integral closure. -/
def restrictClosure (σ : L →ₐ[A] L) : integralClosure A L →ₐ[A] integralClosure A L :=
  (σ.comp (integralClosure A L).val).codRestrict _ (fun r => r.2.map σ)

/-- Semilinear compatibility.  If `τF ∘ φ = φ ∘ σ` and `τB` lifts `τF`, then the transport
intertwines `σ` (restricted to the closure) with `τB`.  This does not construct `τF` or `τB`. -/
theorem transport_equivariant (φ : L →ₐ[A] F) (σ : L →ₐ[A] L) (τF : F →ₐ[A] F)
    (τB : B →ₐ[A] B) (hφ : ∀ x, τF (φ x) = φ (σ x))
    (hτ : ∀ b, algebraMap B F (τB b) = τF (algebraMap B F b)) (r : integralClosure A L) :
    transport (B := B) φ (restrictClosure σ r) = τB (transport (B := B) φ r) := by
  apply algebraMap_injective' (B := B) (F := F)
  rw [algebraMap_transport, hτ, algebraMap_transport, hφ]
  rfl

end Transport

/-- The fraction-field form: `B` a normal domain with fraction field `F`. -/
noncomputable def transportOfNormal {A L F B : Type*} [CommRing A] [CommRing L] [CommRing F]
    [CommRing B] [Algebra A L] [Algebra A F] [Algebra A B] [Algebra B F] [IsScalarTower A B F]
    [IsFractionRing B F] [IsIntegrallyClosed B] (φ : L →ₐ[A] F) :
    integralClosure A L →ₐ[A] B :=
  haveI : IsIntegrallyClosedIn B F := (isIntegrallyClosed_iff_isIntegrallyClosedIn F).mp ‹_›
  transport φ

/-- With the maximal choice `B = integralClosure A F`, the transport exists with no further
hypothesis (instance `IsIntegrallyClosedIn (integralClosure A F) F`). -/
noncomputable example {A L F : Type*} [CommRing A] [CommRing L] [CommRing F] [Algebra A L] [Algebra A F]
    (φ : L →ₐ[A] F) : integralClosure A L →ₐ[A] integralClosure A F := transport φ

/-! ## Task II: unit-twist frame comparison -/

section Twist

variable {ι : Type*} {O : ι → Type*} {P : ι → ι → Type*}
  [∀ i, CommRing (O i)] [∀ i j, CommRing (P i j)]

/-- Coefficient families of the unit twist by `c` (convention `s_i = c(i,j) s_j`). -/
def TwSec (resL : ∀ i j, O i →+* P i j) (resR : ∀ i j, O j →+* P i j)
    (c : ∀ i j, P i j) : Type _ :=
  {s : ∀ i, O i // ∀ i j, resL i j (s i) = c i j * resR i j (s j)}

variable (resL : ∀ i j, O i →+* P i j) (resR : ∀ i j, O j →+* P i j)

/-- Local frame maps `s_i ↦ h_i s_i` glue when `res_L h_i * c = d * res_R h_j`. -/
def frameMap {c d : ∀ i j, P i j} (h : ∀ i, O i)
    (hc : ∀ i j, resL i j (h i) * c i j = d i j * resR i j (h j)) :
    TwSec resL resR c → TwSec resL resR d :=
  fun s => ⟨fun i => h i * s.1 i, fun i j => by
    rw [map_mul, map_mul, s.2 i j, ← mul_assoc, hc, mul_assoc, ← map_mul]⟩

/-- The frame-fixing comparison (`h_i = 1`) is well defined when `c = d` overlapwise. -/
def frameFix {c d : ∀ i j, P i j} (hcd : ∀ i j, c i j = d i j) :
    TwSec resL resR c → TwSec resL resR d :=
  frameMap resL resR (fun _ => 1) (fun i j => by simp [hcd])

/-- `frameFix` leaves every coefficient unchanged. -/
@[simp] theorem frameFix_apply {c d : ∀ i j, P i j} (hcd : ∀ i j, c i j = d i j)
    (s : TwSec resL resR c) (i : ι) : (frameFix resL resR hcd s).1 i = s.1 i := by
  simp [frameFix, frameMap]

/-- Necessity of `c = d`: the frame family `s_i = 1` is a section of the twist by `c`
exactly when `c ≡ 1`; more usefully, if the unit family is a section for both `c` and `d`, then
`c = d` there.  So the frame-fixing comparison has no freedom to absorb a scalar. -/
theorem cocycle_eq_of_frameFix {c d : ∀ i j, P i j}
    (hc : ∀ i j, resL i j 1 = c i j * resR i j 1)
    (hd : ∀ i j, resL i j 1 = d i j * resR i j 1) (i j : ι) : c i j = d i j := by
  have h1 := hc i j; have h2 := hd i j
  simp only [map_one, mul_one] at h1 h2
  rw [← h1, ← h2]

/-- Two frame-fixing comparisons in sequence equal one (identity/coherence on coefficients). -/
theorem frameFix_comp {c d e : ∀ i j, P i j} (h1 : ∀ i j, c i j = d i j)
    (h2 : ∀ i j, d i j = e i j) (s : TwSec resL resR c) :
    frameFix resL resR h2 (frameFix resL resR h1 s) =
      frameFix resL resR (fun i j => (h1 i j).trans (h2 i j)) s := by
  apply Subtype.ext; funext i; simp

end Twist

section Laurent

variable {Rn Rm : Type*} [CommRing Rn] [CommRing Rm]

/-- Forward transition identity: `φ(T_n^2) = (T_m^2)^k`. -/
theorem pulled_forward (φ : Rn →+* Rm) (Tn : Rn) (Tm : Rm) (k : ℕ) (h : φ Tn = Tm ^ k) :
    φ (Tn ^ 2) = (Tm ^ 2) ^ k := by
  rw [map_pow, h, ← pow_mul, ← pow_mul, mul_comm]

/-- Reverse transition identity for units: `φ(T_n^{-2}) = (T_m^{-2})^k`. -/
theorem pulled_reverse (φ : Rn →+* Rm) (Tn : Rnˣ) (Tm : Rmˣ) (k : ℕ)
    (h : φ Tn = (Tm : Rm) ^ k) :
    φ ((Tn⁻¹ : Rnˣ) ^ 2 : Rnˣ) = (((Tm⁻¹ : Rmˣ) ^ 2) ^ k : Rmˣ) := by
  have hu : Units.map φ.toMonoidHom Tn = Tm ^ k := Units.ext (by simpa using h)
  have : Units.map φ.toMonoidHom ((Tn⁻¹) ^ 2) = ((Tm⁻¹) ^ 2) ^ k := by
    rw [map_pow, map_inv, hu, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  simpa using congrArg Units.val this

/-- Exponent coherence for `n ∣ m ∣ l`: `T_n ↦ T_m^k₁ ↦ T_l^(k₂*k₁)`. -/
theorem pulled_comp {Rl : Type*} [CommRing Rl] (φ₁ : Rn →+* Rm) (φ₂ : Rm →+* Rl)
    (Tn : Rn) (Tm : Rm) (Tl : Rl) (k₁ k₂ : ℕ) (h₁ : φ₁ Tn = Tm ^ k₁) (h₂ : φ₂ Tm = Tl ^ k₂) :
    φ₂ (φ₁ (Tn ^ 2)) = (Tl ^ 2) ^ (k₁ * k₂) := by
  rw [pulled_forward φ₁ Tn Tm k₁ h₁, map_pow, pulled_forward φ₂ Tm Tl k₂ h₂, ← pow_mul,
    mul_comm k₂]

end Laurent

end GateAKernels.OrigIdent
