import RequestProject.Zhang.DivisorSheafAdditivity
import RequestProject.Zhang.StacksInputs
import RequestProject.ProjectiveTwists.PNTwistMultiplication

/-!
# Serre vanishing for divisors whose multiple is the hyperplane class

* `curveAmpleTwistMulIso`: `O_X(m) ⊗ O_X(n) ≅ O_X(m + n)` for the twists
  `O_X(n) = ι^* O_{ℙᴺ}(n)` of the arithmetic surface (`curveAmpleTwist`). The
  proof pulls back the chart presentation (`pullbackChartIso`) and multiplies
  the coordinate cocycles (`coordinatePowerCocycle_add_eq`, `chartTensorIso`).
  The branch had this only on `ℙ¹`.
* `divisorSheaf_nsmul_iso_twist`: if `O(mD) ≅ O_X(1)` then
  `O(n(mD)) ≅ O_X(n)` (additivity of divisor sheaves plus the above).
* **`h1_vanishing_of_hyperplane_multiple`**: if `O(mD) ≅ O_X(1)` for some
  `m > 0` (a multiple of `D` is a hyperplane section), then for every `E`,
  `H¹(X, O(kD + E)) = 0` for all `k ≫ 0`. This proves the `q = 1` case of
  `StacksSerreVanishingDivisor` for such `D` from the branch's own Serre vanishing
  (`serreVanishing_curveAmpleTwist`), with no Stacks input. (The `q = 1` case is
  the one Zhang uses.)

Still missing for general numerically positive `D`: a divisor `H` with
`RR.divisorSheaf H ≅ O_X(1)` (a hyperplane section as a Weil divisor), and
the ampleness argument making a multiple of `D` very ample.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
  ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.DRR.Divisor ArithCoh.Projective

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- **`O_X(m) ⊗ O_X(n) ≅ O_X(m + n)`.** -/
def curveAmpleTwistMulIso (m n k : ℤ) (hk : m + n = k) :
    sheafTensor (curveAmpleTwist C m) (curveAmpleTwist C n) ≅ curveAmpleTwist C k :=
  sheafTensorIso
      (pullbackChartIso C.embedding (coordinatePowerCocycle (𝓞 K) C.dimension m)
        (standardOpen_covers (𝓞 K) C.dimension))
      (pullbackChartIso C.embedding (coordinatePowerCocycle (𝓞 K) C.dimension n)
        (standardOpen_covers (𝓞 K) C.dimension)) ≪≫
    chartTensorIso (fun i j => by
        change C.embedding.app _ _ = C.embedding.app _ _ * C.embedding.app _ _
        rw [coordinatePowerCocycle_add_eq (𝓞 K) C.dimension hk i j, map_mul])
      (preimage_iSup_eq_top C.embedding (standardOpen_covers (𝓞 K) C.dimension)) ≪≫
    (pullbackChartIso C.embedding (coordinatePowerCocycle (𝓞 K) C.dimension k)
      (standardOpen_covers (𝓞 K) C.dimension)).symm

variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- If `O(H) ≅ O_X(1)`, then `O((n+1)H) ≅ O_X(n+1)`. -/
theorem divisorSheaf_nsmul_iso_twist (H : RR.Divisor C)
    (eH : RR.divisorSheaf C hregular hdim H ≅ curveAmpleTwist C 1) (n : ℕ) :
    Nonempty (RR.divisorSheaf C hregular hdim ((n + 1) • H) ≅ curveAmpleTwist C (n + 1 : ℕ)) := by
  induction n with
  | zero => rw [zero_add, one_smul]; exact ⟨eH⟩
  | succ n ih =>
      obtain ⟨e⟩ := ih
      obtain ⟨a⟩ := divisorSheaf_add_iso C hregular hdim ((n + 1) • H) H
      rw [succ_nsmul]
      exact ⟨a ≪≫ sheafTensorIso e eH ≪≫
        curveAmpleTwistMulIso C (n + 1 : ℕ) 1 (n + 1 + 1 : ℕ) (by push_cast; ring)⟩

/-- **Serre vanishing (`H¹`) for a divisor with a hyperplane multiple**, from the
branch's own Serre vanishing for `O_X(n)`. -/
theorem h1_vanishing_of_hyperplane_multiple (D : RR.Divisor C) (m : ℕ) (hm : 0 < m)
    (eD : RR.divisorSheaf C hregular hdim (m • D) ≅ curveAmpleTwist C 1) (E : RR.Divisor C) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (k • D + E)) 1) := by
  -- for each residue `r < m`, Serre vanishing for `O(rD + E) ⊗ O_X(n)`
  have hr : ∀ r : Fin m, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Subsingleton (HR (baseHom C.f) (sheafTensor
        (RR.divisorSheaf C hregular hdim ((r : ℕ) • D + E)) (curveAmpleTwist C n)) 1) :=
    fun r => serreVanishing_curveAmpleTwist C hregular hdim _
  choose n₀ hn₀ using hr
  set N₀ : ℕ := Finset.univ.sup n₀
  refine ⟨(N₀ + 1) * m, fun k hk => ?_⟩
  set r : Fin m := ⟨k % m, Nat.mod_lt _ hm⟩
  set q := k / m
  have hq1 : N₀ + 1 ≤ q := by
    rw [Nat.le_div_iff_mul_le hm]; exact hk
  obtain ⟨p, hp⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hk' : k • D + E = (p + 1) • (m • D) + ((r : ℕ) • D + E) := by
    have : k = (p + 1) * m + k % m := by rw [← hp]; exact (Nat.div_add_mod' k m).symm
    rw [this, add_smul, mul_smul]; abel
  obtain ⟨a⟩ := divisorSheaf_add_iso C hregular hdim ((p + 1) • (m • D)) ((r : ℕ) • D + E)
  obtain ⟨b⟩ := divisorSheaf_nsmul_iso_twist C hregular hdim (m • D) eD p
  have hv := hn₀ r (p + 1) (by
    have : n₀ r ≤ N₀ := Finset.le_sup (Finset.mem_univ r)
    omega)
  rw [hk']
  exact HR_subsingleton_of_iso (baseHom C.f)
    (a ≪≫ sheafTensorIso b (Iso.refl _) ≪≫
      ArithCoh.Mumford.SheafTensorSymmetry.sheafTensorCommIso _ _) 1 hv

end ArithCoh.Zhang
