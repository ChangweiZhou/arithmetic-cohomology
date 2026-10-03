module

public import RequestProject.PNCohomology.CechLaurent

/-!
# The normalized prefix–suffix trace pairing on Laurent Čech cochains

On the Laurent Čech cochains of the standard cover of `ℙᴺ`, pair a cochain of
cardinality `p + 1` with one of cardinality `N + 1 - p` by multiplying (Laurent
convolution) the component on the prefix `{0, …, p}` with the component on the
suffix `{p, …, N}` and extracting the coefficient of `X₀⁻¹ ⋯ X_N⁻¹`:

`laurentPairing p x y = [X^{-𝟙}] (x {0,…,p} · y {p,…,N})`.

This is the top component of the Alexander–Whitney cup product followed by the
residue coefficient. The main result is the differential identity

`laurentPairing (p+1) (d x) y + (-1)^p · laurentPairing p x (d y) = 0`

for admissible cochains. Its proof is direct: every term of either expansion that
omits an index `i` other than the cut point is regular in `X_i` on both factors,
so has no `X_i⁻¹`; the two surviving terms carry opposite signs. Multiplication by
a common Laurent polynomial is transposed by the pairing.

Everything here is algebra on finitely supported Laurent sums; the transport to the
actual Čech complexes of the twisting sheaves is a separate step.
-/

@[expose] public section
noncomputable section

open Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {N : ℕ} {R : Type*} [CommRing R]

/-! ### Prefixes, suffixes and the residue exponent -/

/-- The prefix `{0, …, p}` of `Fin (N + 1)`. -/
def pre (N p : ℕ) : Finset (Fin (N + 1)) := univ.filter fun i => (i : ℕ) ≤ p

/-- The suffix `{p, …, N}` of `Fin (N + 1)`. -/
def suf (N p : ℕ) : Finset (Fin (N + 1)) := univ.filter fun i => p ≤ (i : ℕ)

@[simp] lemma mem_pre {p : ℕ} {i : Fin (N + 1)} : i ∈ pre N p ↔ (i : ℕ) ≤ p := by
  simp [pre]

@[simp] lemma mem_suf {p : ℕ} {i : Fin (N + 1)} : i ∈ suf N p ↔ p ≤ (i : ℕ) := by
  simp [suf]

/-- The exponent vector `(-1, …, -1)` of `X₀⁻¹ ⋯ X_N⁻¹`. -/
def topExp (N : ℕ) : Fin (N + 1) → ℤ := fun _ => -1

/-- Removing the last element of the prefix `{0, …, p+1}` gives `{0, …, p}`. -/
lemma pre_succ_erase {p : ℕ} (hp : p + 1 ≤ N) :
    (pre N (p + 1)).erase ⟨p + 1, by omega⟩ = pre N p := by
  ext i
  simp only [mem_erase, mem_pre, ne_eq, Fin.ext_iff]
  omega

/-- Removing the first element of the suffix `{p, …, N}` gives `{p+1, …, N}`. -/
lemma suf_erase {p : ℕ} (hp : p ≤ N) :
    (suf N p).erase ⟨p, by omega⟩ = suf N (p + 1) := by
  ext i
  simp only [mem_erase, mem_suf, ne_eq, Fin.ext_iff]
  omega

lemma card_pre {p : ℕ} (hp : p ≤ N) : (pre N p).card = p + 1 := by
  have : pre N p = Finset.Iic (⟨p, by omega⟩ : Fin (N + 1)) := by
    ext i; simp [Fin.le_def]
  rw [this, Fin.card_Iic]

/-- The sign of inserting `p+1` after the prefix `{0, …, p}`. -/
lemma sgn_pre {p : ℕ} (hp : p + 1 ≤ N) :
    sgn (⟨p + 1, by omega⟩ : Fin (N + 1)) (pre N p) = (-1) ^ (p + 1) := by
  unfold sgn
  have hf : (pre N p).filter (· < (⟨p + 1, by omega⟩ : Fin (N + 1))) = pre N p := by
    ext i
    simp only [mem_filter, mem_pre, and_iff_left_iff_imp, Fin.lt_def]
    omega
  rw [hf, card_pre (by omega)]

/-- The sign of inserting `p` before the suffix `{p+1, …, N}`. -/
lemma sgn_suf {p : ℕ} (hp : p ≤ N) :
    sgn (⟨p, by omega⟩ : Fin (N + 1)) (suf N (p + 1)) = 1 := by
  unfold sgn
  have hf : (suf N (p + 1)).filter (· < (⟨p, by omega⟩ : Fin (N + 1))) = ∅ := by
    ext i
    simp only [mem_filter, mem_suf, Fin.lt_def, notMem_empty, iff_false, not_and, not_lt]
    omega
  rw [hf, card_empty, pow_zero]

/-! ### The residue coefficient of a product -/

/-- A Laurent sum viewed in the Laurent polynomial algebra (convolution product). -/
def toLaurentAlg (f : L (Fin (N + 1)) R) : AddMonoidAlgebra R (Fin (N + 1) → ℤ) := f

@[simp] lemma toLaurentAlg_add (f g : L (Fin (N + 1)) R) :
    toLaurentAlg (f + g) = toLaurentAlg f + toLaurentAlg g := rfl

@[simp] lemma toLaurentAlg_smul (r : R) (f : L (Fin (N + 1)) R) :
    toLaurentAlg (r • f) = r • toLaurentAlg f := rfl

@[simp] lemma toLaurentAlg_zero : toLaurentAlg (0 : L (Fin (N + 1)) R) = 0 := rfl

lemma toLaurentAlg_apply (f : L (Fin (N + 1)) R) (e : Fin (N + 1) → ℤ) :
    toLaurentAlg f e = f e := rfl

/-- The coefficient of `X₀⁻¹ ⋯ X_N⁻¹` in the Laurent product of `f` and `g`. -/
def laurentTrace (f g : L (Fin (N + 1)) R) : R :=
  (toLaurentAlg f * toLaurentAlg g) (topExp N)

/-- The residue coefficient as an `R`-bilinear map. -/
def laurentTraceBilin : L (Fin (N + 1)) R →ₗ[R] L (Fin (N + 1)) R →ₗ[R] R :=
  LinearMap.mk₂ R laurentTrace
    (fun f f' g => by
      simp only [laurentTrace, toLaurentAlg_add, add_mul]
      exact Finsupp.add_apply _ _ _)
    (fun r f g => by
      simp only [laurentTrace, toLaurentAlg_smul, smul_mul_assoc]
      exact Finsupp.smul_apply _ _ _)
    (fun f g g' => by
      simp only [laurentTrace, toLaurentAlg_add, mul_add]
      exact Finsupp.add_apply _ _ _)
    (fun r f g => by
      simp only [laurentTrace, toLaurentAlg_smul, mul_smul_comm]
      exact Finsupp.smul_apply _ _ _)

@[simp] lemma laurentTraceBilin_apply (f g : L (Fin (N + 1)) R) :
    laurentTraceBilin f g = laurentTrace f g := rfl

/-- **Missing-coordinate vanishing.** If neither factor has a negative power of `X_i`,
the product has no `X₀⁻¹ ⋯ X_N⁻¹` term. -/
theorem laurentTrace_eq_zero_of_nonneg (f g : L (Fin (N + 1)) R) (i : Fin (N + 1))
    (hf : ∀ a ∈ f.support, 0 ≤ a i) (hg : ∀ b ∈ g.support, 0 ≤ b i) :
    laurentTrace f g = 0 := by
  classical
  unfold laurentTrace
  rw [AddMonoidAlgebra.mul_apply]
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  change a ∈ f.support at ha
  change b ∈ g.support at hb
  beta_reduce
  rw [if_neg]
  intro hab
  have h1 := congrFun hab i
  have ha' := hf a ha
  have hb' := hg b hb
  simp only [Pi.add_apply, topExp] at h1
  omega

/-- Admissibility for a set not containing `i` forbids negative powers of `X_i`. -/
lemma nonneg_of_adm {n : ℤ} {I : Finset (Fin (N + 1))} {f : L (Fin (N + 1)) R}
    (hf : Adm n I f) {i : Fin (N + 1)} (hi : i ∉ I) : ∀ a ∈ f.support, 0 ≤ a i := by
  intro a ha
  by_contra hneg
  exact hi ((hf a ha).2 (mem_neg.2 (not_le.1 hneg)))

/-! ### The prefix–suffix pairing -/

/-- **The normalized prefix–suffix pairing** of a cochain on prefixes and one on suffixes. -/
def laurentPairing (p : ℕ) (x y : (constSys (Fin (N + 1)) R).Cochain) : R :=
  laurentTrace (x (pre N p)) (y (suf N p))

lemma laurentPairing_add_left (p : ℕ) (x x' y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p (x + x') y = laurentPairing p x y + laurentPairing p x' y :=
  LinearMap.map_add₂ laurentTraceBilin _ _ _

lemma laurentPairing_add_right (p : ℕ) (x y y' : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p x (y + y') = laurentPairing p x y + laurentPairing p x y' :=
  (laurentTraceBilin (x (pre N p))).map_add _ _

lemma laurentPairing_smul_left (p : ℕ) (r : R) (x y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p (r • x) y = r * laurentPairing p x y :=
  LinearMap.map_smul₂ laurentTraceBilin r _ _

lemma laurentPairing_smul_right (p : ℕ) (r : R) (x y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p x (r • y) = r * laurentPairing p x y :=
  (laurentTraceBilin (x (pre N p))).map_smul r _

/-- The residue coefficient is `ℤ`-linear in its first argument. -/
lemma laurentTrace_zsmul_left (k : ℤ) (f g : L (Fin (N + 1)) R) :
    laurentTrace (k • f) g = (k : R) * laurentTrace f g := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (laurentTraceBilin.flip g) k f

/-- The residue coefficient is `ℤ`-linear in its second argument. -/
lemma laurentTrace_zsmul_right (k : ℤ) (f g : L (Fin (N + 1)) R) :
    laurentTrace f (k • g) = (k : R) * laurentTrace f g := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (laurentTraceBilin f) k g

/-- Expanding the differential on the prefix `{0, …, p+1}`: only the term omitting
`p+1` survives. -/
theorem laurentPairing_d_left {n m : ℤ} (x y : (constSys (Fin (N + 1)) R).Cochain)
    (hx : AdmC n x) (hy : AdmC m y) {p : ℕ} (hp : p + 1 ≤ N) :
    laurentPairing (p + 1) ((constSys (Fin (N + 1)) R).d x) y =
      (-1 : R) ^ (p + 1) * laurentTrace (x (pre N p)) (y (suf N (p + 1))) := by
  classical
  have hexp : laurentPairing (p + 1) ((constSys (Fin (N + 1)) R).d x) y =
      ∑ i ∈ pre N (p + 1), laurentTrace (sgn i ((pre N (p + 1)).erase i) •
        x ((pre N (p + 1)).erase i)) (y (suf N (p + 1))) := by
    unfold laurentPairing
    rw [System.d_apply]
    simp only [LinearMap.id_apply]
    exact map_sum (laurentTraceBilin.flip (y (suf N (p + 1)))) _ _
  have hmem : (⟨p + 1, by omega⟩ : Fin (N + 1)) ∈ pre N (p + 1) := by simp
  rw [hexp, Finset.sum_eq_single ⟨p + 1, by omega⟩]
  · rw [pre_succ_erase hp, sgn_pre hp, laurentTrace_zsmul_left]
    push_cast
    ring
  · intro i hi hne
    have hi' : (i : ℕ) ≤ p := by
      rw [mem_pre] at hi
      have : (i : ℕ) ≠ p + 1 := fun h => hne (Fin.ext h)
      omega
    rw [laurentTrace_zsmul_left, laurentTrace_eq_zero_of_nonneg _ _ i
      (nonneg_of_adm (hx _) (by simp)) (nonneg_of_adm (hy _) (by simp; omega)), mul_zero]
  · intro h
    exact absurd hmem h

/-- Expanding the differential on the suffix `{p, …, N}`: only the term omitting
`p` survives, with sign `+1`. -/
theorem laurentPairing_d_right {n m : ℤ} (x y : (constSys (Fin (N + 1)) R).Cochain)
    (hx : AdmC n x) (hy : AdmC m y) {p : ℕ} (hp : p + 1 ≤ N) :
    laurentPairing p x ((constSys (Fin (N + 1)) R).d y) =
      laurentTrace (x (pre N p)) (y (suf N (p + 1))) := by
  classical
  have hexp : laurentPairing p x ((constSys (Fin (N + 1)) R).d y) =
      ∑ i ∈ suf N p, laurentTrace (x (pre N p))
        (sgn i ((suf N p).erase i) • y ((suf N p).erase i)) := by
    unfold laurentPairing
    rw [System.d_apply]
    simp only [LinearMap.id_apply]
    exact map_sum (laurentTraceBilin (x (pre N p))) _ _
  have hmem : (⟨p, by omega⟩ : Fin (N + 1)) ∈ suf N p := by simp
  rw [hexp, Finset.sum_eq_single ⟨p, by omega⟩]
  · rw [suf_erase (by omega), sgn_suf (by omega), laurentTrace_zsmul_right]
    push_cast
    ring
  · intro i hi hne
    have hi' : p < (i : ℕ) := by
      rw [mem_suf] at hi
      have : (i : ℕ) ≠ p := fun h => hne (Fin.ext h)
      omega
    rw [laurentTrace_zsmul_right, laurentTrace_eq_zero_of_nonneg _ _ i
      (nonneg_of_adm (hx _) (by simp; omega)) (nonneg_of_adm (hy _) (by simp)), mul_zero]
  · intro h
    exact absurd hmem h

/-- **The differential identity of the prefix–suffix trace pairing.** For admissible Laurent
cochains, `τ_{p+1}(d x, y) + (-1)^p τ_p(x, d y) = 0`. -/
theorem laurentPairing_d {n m : ℤ} (x y : (constSys (Fin (N + 1)) R).Cochain)
    (hx : AdmC n x) (hy : AdmC m y) {p : ℕ} (hp : p + 1 ≤ N) :
    laurentPairing (p + 1) ((constSys (Fin (N + 1)) R).d x) y +
      (-1 : R) ^ p * laurentPairing p x ((constSys (Fin (N + 1)) R).d y) = 0 := by
  rw [laurentPairing_d_left x y hx hy hp, laurentPairing_d_right x y hx hy hp]
  ring

/-! ### Multiplication is transposed by the pairing -/

/-- Multiplication of every component of a Laurent cochain by a fixed Laurent sum. -/
def mulCochain (σ : L (Fin (N + 1)) R) (x : (constSys (Fin (N + 1)) R).Cochain) :
    (constSys (Fin (N + 1)) R).Cochain := fun I => toLaurentAlg σ * toLaurentAlg (x I)

lemma toLaurentAlg_mulCochain (σ : L (Fin (N + 1)) R) (x : (constSys (Fin (N + 1)) R).Cochain)
    (I : Finset (Fin (N + 1))) :
    toLaurentAlg (mulCochain σ x I) = toLaurentAlg σ * toLaurentAlg (x I) := rfl

/-- **Transpose identity.** Multiplying either argument by the same Laurent sum gives the same
value, in every complementary degree. -/
theorem laurentPairing_mulCochain (σ : L (Fin (N + 1)) R) (p : ℕ)
    (x y : (constSys (Fin (N + 1)) R).Cochain) :
    laurentPairing p (mulCochain σ x) y = laurentPairing p x (mulCochain σ y) := by
  unfold laurentPairing laurentTrace
  rw [toLaurentAlg_mulCochain, toLaurentAlg_mulCochain,
    show toLaurentAlg σ * toLaurentAlg (x (pre N p)) * toLaurentAlg (y (suf N p)) =
      toLaurentAlg (x (pre N p)) * (toLaurentAlg σ * toLaurentAlg (y (suf N p))) by ring]

end ArithCoh.PNSerre
