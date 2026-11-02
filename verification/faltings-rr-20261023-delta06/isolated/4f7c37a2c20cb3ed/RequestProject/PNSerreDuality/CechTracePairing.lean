module

public import RequestProject.PNSerreDuality.LaurentTracePairingContinuation
public import RequestProject.PNSerreDuality.ActualMatrix
public import RequestProject.PNSerreDuality.SheafCechComplex
public import RequestProject.PNCohomology.PNTop

/-!
# The normalized trace pairing on the actual Čech cochains of the twisting sheaves

On `ℙ^{m+1}_R` with its standard cover, pair an actual Čech cochain `x` of `O(a)` and an
actual Čech cochain `y` of `O(b)` by expanding both in the existing Laurent coordinates
(`ΛC`, which identifies sections on `D₊(X_I)` with admissible Laurent sums, compatibly with
restriction) and applying the prefix–suffix residue pairing:

`cechTracePairing p x y = [X^{-𝟙}] (x_{0,…,p} · y_{p,…,m+1})`.

Proved here, for arbitrary cochains (not only cocycles):

* `cechTracePairingLin`: the pairing is `R`-bilinear for the canonical base action on the
  actual base-linear Čech terms;
* `cechTracePairing_d`: the differential identity
  `τ_{p+1}(d x, y) + (-1)^p τ_p(x, d y) = 0`;
* `cechTracePairing_globalSectionMul`: multiplication by a genuine global section is
  transposed, in every complementary degree;
* `cechTracePairing_eq_serrePairingPN`: on a global section and a top cocycle it is the
  accepted normalized S5A pairing (cup product followed by the normalized trace).

No cochain map into a dual complex, no quasi-isomorphism and no statement about the S3B
resolution is asserted here.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (m : ℕ)

/-- **The normalized prefix–suffix trace pairing** on actual Čech cochains of `O(a)` and `O(b)`
on `ℙ^{m+1}_R`. -/
def cechTracePairing {a b : ℤ} (p : ℕ) (x : (pnS R (m + 1) a).Cochain)
    (y : (pnS R (m + 1) b).Cochain) : R :=
  laurentPairing p (ΛC a x) (ΛC b y)

/-- **Differential identity** on actual cochains vanishing on the empty index. -/
theorem cechTracePairing_d {a b : ℤ} {p : ℕ} (hp : p + 1 ≤ m + 1)
    (x : (pnS R (m + 1) a).Cochain) (y : (pnS R (m + 1) b).Cochain)
    (hx0 : x ∅ = 0) (hy0 : y ∅ = 0) :
    cechTracePairing R m (p + 1) ((pnS R (m + 1) a).d x) y +
      (-1 : R) ^ p * cechTracePairing R m p x ((pnS R (m + 1) b).d y) = 0 := by
  unfold cechTracePairing
  rw [ΛC_d a x hx0, ΛC_d b y hy0]
  exact laurentPairing_d _ _ (ΛC_adm a x) (ΛC_adm b y) hp

/-! ### Bilinearity on the actual base-linear Čech terms -/

/-- The actual base-linear Čech cochains of `O(n)` of cardinality `k`. -/
abbrev twistCochains (n : ℤ) (k : ℕ) :=
  concentratedCochains
    (baseCechSystem (baseAction (pnBase R (m + 1)) (PNTwist R (m + 1) n)) (pnSys R (m + 1))) k

/-- An actual base-linear cochain, viewed in the underlying abelian Čech system (the same
sections and restrictions). -/
def toPnCochain {n : ℤ} {k : ℕ} (x : twistCochains R m n k) : (pnS R (m + 1) n).Cochain :=
  fun I => x.val I

lemma toPnCochain_add {n : ℤ} {k : ℕ} (x x' : twistCochains R m n k) :
    toPnCochain R m (x + x') = toPnCochain R m x + toPnCochain R m x' := rfl

/-- The base action on actual cochains is scalar multiplication of Laurent expansions. -/
lemma ΛC_baseSmul {n : ℤ} {k : ℕ} (r : R) (x : twistCochains R m n k) :
    ΛC n (toPnCochain R m (r • x)) = r • ΛC n (toPnCochain R m x) :=
  ΛC_mapCochain_baseAct m n r (toPnCochain R m x)

/-- **The trace pairing as an `R`-bilinear map** between the actual Čech terms of
cardinalities `p + 1` and `q + 1`. -/
def cechTracePairingLin (a b : ℤ) (p q : ℕ) :
    twistCochains R m a (p + 1) →ₗ[R] twistCochains R m b (q + 1) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y => cechTracePairing R m p (toPnCochain R m x) (toPnCochain R m y))
    (fun x x' y => by
      beta_reduce
      unfold cechTracePairing
      rw [toPnCochain_add, ΛC_add, laurentPairing_add_left])
    (fun r x y => by
      beta_reduce
      unfold cechTracePairing
      rw [ΛC_baseSmul, laurentPairing_smul_left]
      rfl)
    (fun x y y' => by
      beta_reduce
      unfold cechTracePairing
      rw [toPnCochain_add, ΛC_add, laurentPairing_add_right])
    (fun r x y => by
      beta_reduce
      unfold cechTracePairing
      rw [ΛC_baseSmul, laurentPairing_smul_right]
      rfl)

@[simp] lemma cechTracePairingLin_apply (a b : ℤ) (p q : ℕ) (x : twistCochains R m a (p + 1))
    (y : twistCochains R m b (q + 1)) :
    cechTracePairingLin R m a b p q x y =
      cechTracePairing R m p (toPnCochain R m x) (toPnCochain R m y) := rfl

/-! ### Multiplication by a genuine global section -/

/-- A global section has the same Laurent expansion on every standard intersection. -/
lemma Λ_globalSection {d : ℤ} (s : Γ(PNTwist R (m + 1) d, ⊤))
    {I : Finset (Fin (m + 2))} (hI : I.Nonempty) :
    Λ d hI (twistRes d le_top s) = θ0fun m d s := by
  rw [← globalLaurent_full R m d s, ← Λ_res d hI univ_nonempty (subset_univ I)
    ((pnSys R (m + 1)).anti (subset_univ I)) (twistRes d le_top s), twistRes_twistRes]

/-- **Laurent expansion of multiplication by a global section**, in every component. -/
theorem ΛC_globalSectionMul {d b k : ℤ} (hk : d + b = k) (s : Γ(PNTwist R (m + 1) d, ⊤))
    (c : (pnS R (m + 1) b).Cochain) :
    ΛC k (mapCochain ((SheafOfModules.toSheaf _).map (globalSectionMul R (m + 1) hk s))
      (pnSys R (m + 1)) c) = mulCochain (θ0fun m d s) (ΛC b c) := by
  funext I
  by_cases hI : I.Nonempty
  · rw [ΛC_pos _ _ hI]
    change Λ k hI (PNTwist_mul R (m + 1) hk _ (twistRes d le_top s) (c I)) =
      toLaurentAlg (θ0fun m d s) * toLaurentAlg (ΛC b c I)
    rw [laurent_mul, ΛC_pos _ _ hI, Λ_globalSection R m s hI]
    rfl
  · rw [ΛC, dif_neg hI]
    change (0 : L (Fin (m + 2)) R) = toLaurentAlg (θ0fun m d s) * toLaurentAlg (ΛC b c I)
    rw [ΛC, dif_neg hI, toLaurentAlg_zero, mul_zero]

/-- **Transpose identity for multiplication by a genuine section**, for arbitrary cochains in
every complementary degree. -/
theorem cechTracePairing_globalSectionMul {d a a' b b' : ℤ} (ha : d + a = a') (hb : d + b = b')
    (s : Γ(PNTwist R (m + 1) d, ⊤)) (p : ℕ) (x : (pnS R (m + 1) a).Cochain)
    (y : (pnS R (m + 1) b).Cochain) :
    cechTracePairing R m p
        (mapCochain ((SheafOfModules.toSheaf _).map (globalSectionMul R (m + 1) ha s))
          (pnSys R (m + 1)) x) y =
      cechTracePairing R m p x
        (mapCochain ((SheafOfModules.toSheaf _).map (globalSectionMul R (m + 1) hb s))
          (pnSys R (m + 1)) y) := by
  unfold cechTracePairing
  rw [ΛC_globalSectionMul R m ha s x, ΛC_globalSectionMul R m hb s y]
  exact laurentPairing_mulCochain _ p _ _

/-! ### Agreement with the accepted S5A normalization -/

lemma pre_zero : pre (m + 1) 0 = ({0} : Finset (Fin (m + 2))) := by
  ext i
  rw [mem_pre, mem_singleton, Fin.ext_iff, Fin.val_zero]
  constructor <;> intro h <;> omega

lemma suf_zero : suf (m + 1) 0 = (univ : Finset (Fin (m + 2))) := by
  ext i
  rw [mem_suf]
  exact iff_of_true (Nat.zero_le _) (mem_univ _)

set_option maxHeartbeats 800000 in
/-- **Normalization.** On the Čech cocycle of a global section and a top Čech cocycle, the
cochain pairing is the accepted S5A pairing of their cohomology classes. -/
theorem cechTracePairing_eq_serrePairingPN (n : ℤ)
    (x : HR (pnBase R (m + 1)) (PNTwist R (m + 1) n) 0)
    (z : (pnS R (m + 1) (-n - (m + 1 : ℕ) - 1)).Cochain)
    (hz : (pnS R (m + 1) (-n - (m + 1 : ℕ) - 1)).Conc (m + 2) z)
    (hdz : (pnS R (m + 1) (-n - (m + 1 : ℕ) - 1)).d z = 0) :
    cechTracePairing R m 0 (δ0 m n (H0AddEquiv (modAb (PNTwist R (m + 1) n)) ⊤ x)) z =
      serrePairingPN R (Nat.succ_pos m) n x
        (pnCechClass (R := R) (N := m + 1) (-n - (m + 1 : ℕ) - 1) m z hz hdz) := by
  rw [serrePairingPN_apply]
  have hk : n + (-n - (m + 1 : ℕ) - 1) = -(((m + 1 : ℕ) : ℤ) + 1) := by ring
  change _ = pnTrace R (Nat.succ_pos m)
    (globalSectionMulCohomology R (m + 1) hk
      (H0AddEquiv (modAb (PNTwist R (m + 1) n)) ⊤ x) (m + 1)
      (pnCechClass (R := R) (N := m + 1) (-n - (m + 1 : ℕ) - 1) m z hz hdz))
  rw [globalSectionMulCohomology_cech, pnTrace_laurentC, globalSectionMulCochain_laurent]
  unfold cechTracePairing laurentPairing laurentTrace
  rw [pre_zero, suf_zero]
  rfl

end ArithCoh.PNSerre
