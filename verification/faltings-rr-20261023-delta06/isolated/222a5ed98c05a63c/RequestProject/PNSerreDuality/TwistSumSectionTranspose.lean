module

public import RequestProject.PNSerreDuality.TwistSumSectionHom

/-!
# The actual local transpose of a finite twist-sum morphism

The transpose is independently defined by the genuine coproduct injections and the
canonical twist multiplication, using the actual chart quotient of each matrix entry.
Its compatibility with section Hom is then proved by evaluating the genuine pairing.
On Laurent coordinates it is precisely the transposed, unchanged polynomial matrix.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Finset ArithCoh.Geom
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.Laurent
  ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}
  {A A' : Type} [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  {n : A → ℤ} {n' : A' → ℤ}
  (f : twistSum R N n ⟶ twistSum R N n') (k : ℤ)

/-- The local transpose, constructed directly from actual twist multiplication. -/
def twistSumSectionTranspose (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a) :
    Γ(twistSum R N (fun b' => k - n' b'), V) →ₗ[Γ(space R N, V)]
      Γ(twistSum R N (fun b => k - n b), V) :=
  { toFun := fun y =>
      ∑ b, (twistSumι R N (fun c => k - n c) b).app V
        (∑ b', PNTwist_mul R N
          (show (n' b' - n b) + (k - n' b') = k - n b by ring) V
          (twistRes (n' b' - n b) hV (chartQuot (twistSumEntry R N f b' b) a))
          ((twistSumπ R N (fun c' => k - n' c') b').app V y))
    map_add' := fun y z => by
      simp only [map_add, sum_add_distrib]
    map_smul' := fun r y => by
      simp only [Scheme.Modules.Hom.app_smul, map_smul, smul_sum, RingHom.id_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [← smul_sum, Scheme.Modules.Hom.app_smul] }

/-- The definition is an explicit sum of injections of multiplied actual sections. -/
theorem twistSumSectionTranspose_apply (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b' => k - n' b'), V)) :
    twistSumSectionTranspose f k a hV y =
      ∑ b, (twistSumι R N (fun c => k - n c) b).app V
        (∑ b', PNTwist_mul R N
          (show (n' b' - n b) + (k - n' b') = k - n b by ring) V
          (twistRes (n' b' - n b) hV (chartQuot (twistSumEntry R N f b' b) a))
          ((twistSumπ R N (fun c' => k - n' c') b').app V y)) := rfl

/-- Each output component is the literal finite sum of twist products. -/
theorem twistSumSectionTranspose_component (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b' => k - n' b'), V)) (b : A) :
    (twistSumπ R N (fun c => k - n c) b).app V
        (twistSumSectionTranspose f k a hV y) =
      ∑ b', PNTwist_mul R N
        (show (n' b' - n b) + (k - n' b') = k - n b by ring) V
        (twistRes (n' b' - n b) hV (chartQuot (twistSumEntry R N f b' b) a))
        ((twistSumπ R N (fun c' => k - n' c') b').app V y) := by
  rw [twistSumSectionTranspose_apply, map_sum, sum_eq_single b]
  · change (twistSumι R N (fun c => k - n c) b ≫
      twistSumπ R N (fun c => k - n c) b).app V _ = _
    rw [twistSumι_π_self]
    rfl
  · intro c _ hcb
    change (twistSumι R N (fun c => k - n c) c ≫
      twistSumπ R N (fun c => k - n c) b).app V _ = 0
    rw [twistSumι_π_ne _ hcb]
    rfl
  · intro hb
    exact absurd (mem_univ b) hb

omit [Fintype A'] in
/-- The original morphism acts in a chart through its actual chart quotients. -/
theorem twistCoord_twistSumMap (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (x : Γ(twistSum R N n, V)) (b' : A') :
    twistCoord (n' b') a hV ((twistSumπ R N n' b').app V (f.app V x)) =
      ∑ b, twistCoord (n' b' - n b) a hV
        (twistRes (n' b' - n b) hV (chartQuot (twistSumEntry R N f b' b) a)) *
        twistCoord (n b) a hV ((twistSumπ R N n b).app V x) := by
  conv_lhs => rw [twistSum_app_decomp n V x]
  rw [map_sum, map_sum, map_sum]
  refine sum_congr rfl fun b _ => ?_
  change twistCoord (n' b') a hV
    ((twistSumEntry R N f b' b).app V ((twistSumπ R N n b).app V x)) = _
  rw [twistHom_eq_mul _ a hV, twistChartSections_mul]

/-- Under the genuine multiplication pairing, the explicit transpose is precomposition
with the original sheaf morphism's actual section-linear map. -/
theorem twistSumSectionHomEquiv_transpose (a : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a)
    (y : Γ(twistSum R N (fun b' => k - n' b'), V)) :
    twistSumSectionHomEquiv n k a hV (twistSumSectionTranspose f k a hV y) =
      (twistSumSectionHomEquiv n' k a hV y).comp (f.val.app (op V)).hom := by
  apply LinearMap.ext
  intro x
  apply (twistCoord k a hV).injective
  change twistCoord k a hV
      (twistSumSectionHomEquiv n k a hV (twistSumSectionTranspose f k a hV y) x) =
    twistCoord k a hV (twistSumSectionHomEquiv n' k a hV y (f.app V x))
  rw [twistCoord_twistSumSectionHomEquiv, twistCoord_twistSumSectionHomEquiv]
  simp_rw [twistSumSectionTranspose_component, map_sum, twistChartSections_mul,
    twistCoord_twistSumMap f a hV, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b' _ => sum_congr rfl fun b _ => ?_
  ring

/-- Laurent coordinates of the actual transpose use the same polynomial matrix entries,
with their indices transposed, exactly as in `PolyData.dual`. -/
theorem Λ_twistSumSectionTranspose {I : Finset (Fin (N + 1))}
    (hI : I.Nonempty) {a : Fin (N + 1)} (ha : a ∈ I)
    (y : Γ(twistSum R N (fun b' => k - n' b'), stdInter R N I)) (b : A) :
    Λ (k - n b) hI
        ((twistSumπ R N (fun c => k - n c) b).app _
          (twistSumSectionTranspose f k a (Finset.inf_le ha) y)) =
      ∑ b', toLaurentAlg (twistSumMat R N f b' b) *
        toLaurentAlg (Λ (k - n' b') hI
          ((twistSumπ R N (fun c' => k - n' c') b').app _ y)) := by
  rw [twistSumSectionTranspose_component, map_sum]
  refine sum_congr rfl fun b' _ => ?_
  rw [laurent_mul, Λ_chartQuot _ hI ha, chartSigma_eq _ a 0]
  rfl

/-- The explicit construction agrees on the overlap of any two standard charts. -/
theorem twistSumSectionTranspose_chart_independent (a a' : Fin (N + 1))
    {V : (space R N).Opens} (hV : V ≤ stdOpen R N a) (hV' : V ≤ stdOpen R N a') :
    twistSumSectionTranspose f k a hV = twistSumSectionTranspose f k a' hV' := by
  apply LinearMap.ext
  intro y
  rw [twistSumSectionTranspose_apply, twistSumSectionTranspose_apply]
  refine sum_congr rfl fun b _ => congrArg ((twistSumι R N (fun c => k - n c) b).app V)
    (sum_congr rfl fun b' _ => ?_)
  rw [chartQuot_overlap _ a a' hV hV']

/-- The explicit transpose commutes with the genuine sheaf restrictions. -/
theorem twistSumSectionTranspose_res (a : Fin (N + 1))
    {U V : (space R N).Opens} (hU : U ≤ stdOpen R N a) (h : V ≤ U)
    (y : Γ(twistSum R N (fun b' => k - n' b'), U)) :
    (twistSum R N (fun b => k - n b)).presheaf.map (homOfLE h).op
        (twistSumSectionTranspose f k a hU y) =
      twistSumSectionTranspose f k a (h.trans hU)
        ((twistSum R N (fun b' => k - n' b')).presheaf.map (homOfLE h).op y) := by
  rw [twistSumSectionTranspose_apply, twistSumSectionTranspose_apply, map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [← modules_app_res, map_sum]
  apply congrArg ((twistSumι R N (fun c => k - n c) b).app V)
  refine sum_congr rfl fun b' _ => ?_
  rw [PNTwist_mul_res, modules_app_res]
  congr 1

end ArithCoh.PNSerre
