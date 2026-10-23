import GateASourceConstants
import GateALevelTower
import GateALevelActionCompat
import ActualOriginalTateChain
import GateARootChainToChain
import LocalSourceBindingFormalThetaDomain

/-!
# Gate A, obligation 1: `ConstTower` specialized to the ACTUAL constants `O_{K_N}`

`GateASourceConstants` constructs, inside ONE algebraic closure `Ω` of `K = Frac(A)`, the fields
`K_N = K(μ_N(Ω), q_N)` from one coherent chain of roots, and `O_{K_N}`. This module

* packages them as a `ConstTower` (`srcTower`): constants `O_{K_N}`, ideals `rad(I·O_{K_N})`,
  node parameters `q_N = q^{1/N}`, inclusions `O_{K_N} ⊆ O_{K_M}` (`N ∣ M`) — so the already
  checked `towerMap_refl` / `towerMap_trans` / `tower_coeff_pullback` hold for it;
* proves the level-one marking: `towerCover 1 ≅` the cusp root cover over the original
  `(A, I, q)` (`srcLevelOneIso`);
* gives the base-change projection from level `m` to the cusp root cover over the original
  `(A, I, p)` with the ORIGINAL prescribed root `p` (`srcLevelRootBaseChange`), since `q_m = p`;
* transports the level compatibility of the intrinsic `μ_N` actions (`srcNode_action`), with
  roots of unity descended by `ζ' ↦ ζ'^{M/N}` (no primitive-root choice, no cyclotomic twist),
  and the surjectivity of that descent;
* specializes everything to the ORIGINAL data: `A = O_{K_w}` (`Integers D w`),
  `K = K_w` (`completionAt D.Kt w`), `Ω = AlgebraicClosure K_w`, `I` its maximal ideal, the
  ORIGINAL prescribed `2ℓ`-th root `parameter` and `q = tateParameter` (`actualTower`,
  `actualLevelOneIso`, `actualLevelTwoEllBaseChange`, `actualTower_q_twoEll`).

SCOPE: these are the constants and cover transitions of the source level system. They do not by
themselves construct the second theta/Kummer action, the tempered comparison, or
`JointNativeAt`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Iut.SourceFaithful.GateASourceConstTower

open GateASourceConstants GateALevelRootCover GateALevelRootCover.ConstTower GateALevelNodeMap
  GateANodeCuspRoot GateANodeCuspTheta GateACuspRootSymmetry GateALevelActionCompat
  GateARootChainCuspCoeff GateACuspRootAlgebra

instance pnat_neZero (n : ℕ+) : NeZero (n : ℕ) := ⟨n.ne_zero⟩

section Generic

variable (A K Ω : Type u) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω]
  [Algebra.IsAlgebraic K Ω] [CharZero K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (I : Ideal A) (p : A) (m : ℕ) (hp : p ^ m ∈ I)

/-- **The source constant tower** `n ↦ (O_{K_n}, rad(I·O_{K_n}), q_n)`. -/
def srcTower : ConstTower.{u} where
  R n := Oring A K (rts p m Ω) n
  ring _ := inferInstance
  noeth _ := inferInstance
  I n := levelIdeal I (rts p m Ω) n
  q n := qElt K p m n.pos
  q_mem n := qElt_mem p m I hp n.pos
  φ n m' h := levelHom (Kfield_le p m n.pos h m'.pos)
  φ_le _ _ _ := radIdeal_map_le I _
  φ_q n m' h := levelHom_qElt p m n.pos h m'.pos
  φ_refl _ := incl_refl _
  φ_trans _ _ _ _ _ := incl_trans _ _ _

theorem srcTower_R (n : ℕ+) : (srcTower A K Ω I p m hp).R n = Oring A K (rts p m Ω) n := rfl

theorem srcTower_q (n : ℕ+) : (srcTower A K Ω I p m hp).q n = qElt K p m n.pos := rfl

/-- At level `m` the tower's node parameter is the ORIGINAL prescribed root `p`. -/
theorem srcTower_q_at (hm : 0 < m) :
    (srcTower A K Ω I p m hp).q ⟨m, hm⟩ =
      algebraMap A (Oring A K (rts p m Ω) m) p := qElt_at p m hm

/-! ### Level-one marking -/

variable (hI : I.IsRadical) (q₀ : A) (hq₀ : p ^ m = q₀) (hq₀I : q₀ ∈ I)

theorem oneEquiv_le : I.map (oneEquiv (K := K) (Ω := Ω) p m).toRingHom ≤
    (srcTower A K Ω I p m hp).I 1 :=
  le_radIdeal I _

include hI in
theorem oneEquiv_symm_le :
    ((srcTower A K Ω I p m hp).I 1).map (oneEquiv (K := K) (Ω := Ω) p m).symm.toRingHom ≤ I := by
  rw [Ideal.map_le_iff_le_comap]
  rintro x ⟨n, hn⟩
  change (oneEquiv (K := K) (Ω := Ω) p m).symm x ∈ I
  apply hI
  refine ⟨n, ?_⟩
  rw [← map_pow]
  have hmap : I.map (algebraMap A (Oring A K (rts p m Ω) 1)) =
      I.map ((oneEquiv (K := K) (Ω := Ω) p m : A ≃+* _) : A →+* _) := rfl
  change x ^ n ∈ I.map (algebraMap A (Oring A K (rts p m Ω) 1)) at hn
  rw [hmap, Ideal.map_comap_of_equiv] at hn
  exact hn

include hq₀ in
theorem oneEquiv_q₀ : (oneEquiv (K := K) (Ω := Ω) p m).toRingHom q₀ =
    (srcTower A K Ω I p m hp).q 1 ^ 1 :=
  (by rw [← hq₀]; exact oneEquiv_q p m : _ = (srcTower A K Ω I p m hp).q 1).trans (pow_one _).symm

include hq₀ in
theorem oneEquiv_symm_q : (oneEquiv (K := K) (Ω := Ω) p m).symm.toRingHom
    ((srcTower A K Ω I p m hp).q 1) = q₀ ^ 1 := by
  refine Eq.trans ?_ (pow_one q₀).symm
  rw [← hq₀]
  change (oneEquiv (K := K) (Ω := Ω) p m).symm (qElt K p m Nat.one_pos) = p ^ m
  rw [← oneEquiv_q p m, RingEquiv.symm_apply_apply]

/-- `towerCover 1 ⟶` the cusp root cover over the original `(A, I, q₀)`. -/
def srcOneToOrig :
    ((srcTower A K Ω I p m hp).towerCover 1).toLocallyRingedSpace ⟶
      (cuspRootChainCover A I q₀ I.fg_of_isNoetherianRing hq₀I (1 : ℕ+).pos).toLocallyRingedSpace :=
  cuspLevelMap I ((srcTower A K Ω I p m hp).I 1) (oneEquiv (K := K) (Ω := Ω) p m).toRingHom
    (oneEquiv_le A K Ω I p m hp) q₀ ((srcTower A K Ω I p m hp).q 1) 1
    (oneEquiv_q₀ A K Ω I p m hp q₀ hq₀) (one_mul _) hq₀I ((srcTower A K Ω I p m hp).q_mem 1)
    (1 : ℕ+).pos (1 : ℕ+).pos

/-- The cusp root cover over the original `(A, I, q₀)` `⟶ towerCover 1`. -/
def origToSrcOne :
    (cuspRootChainCover A I q₀ I.fg_of_isNoetherianRing hq₀I (1 : ℕ+).pos).toLocallyRingedSpace ⟶
      ((srcTower A K Ω I p m hp).towerCover 1).toLocallyRingedSpace :=
  cuspLevelMap ((srcTower A K Ω I p m hp).I 1) I (oneEquiv (K := K) (Ω := Ω) p m).symm.toRingHom
    (oneEquiv_symm_le A K Ω I p m hp hI) ((srcTower A K Ω I p m hp).q 1) q₀ 1
    (oneEquiv_symm_q A K Ω I p m hp q₀ hq₀) (one_mul _) ((srcTower A K Ω I p m hp).q_mem 1) hq₀I
    (1 : ℕ+).pos (1 : ℕ+).pos

/-- **Level-one marking**: the level-one cover of the source tower is the cusp root cover over
the ORIGINAL `(A, I, q₀)`. -/
def srcLevelOneIso :
    ((srcTower A K Ω I p m hp).towerCover 1).toLocallyRingedSpace ≅
      (cuspRootChainCover A I q₀ I.fg_of_isNoetherianRing hq₀I (1 : ℕ+).pos).toLocallyRingedSpace
    where
  hom := srcOneToOrig A K Ω I p m hp q₀ hq₀ hq₀I
  inv := origToSrcOne A K Ω I p m hp hI q₀ hq₀ hq₀I
  hom_inv_id := cuspLevelMap_comp_eq_id ((srcTower A K Ω I p m hp).I 1) I
    ((srcTower A K Ω I p m hp).q 1) q₀ ((srcTower A K Ω I p m hp).q_mem 1) hq₀I
    (1 : ℕ+).pos (1 : ℕ+).pos (oneEquiv (K := K) (Ω := Ω) p m).symm.toRingHom
    (oneEquiv (K := K) (Ω := Ω) p m).toRingHom
    (RingHom.ext fun x => (oneEquiv (K := K) (Ω := Ω) p m).apply_symm_apply x)
    (oneEquiv_symm_le A K Ω I p m hp hI) (oneEquiv_le A K Ω I p m hp) 1 1 (one_mul 1)
    (oneEquiv_symm_q A K Ω I p m hp q₀ hq₀) (oneEquiv_q₀ A K Ω I p m hp q₀ hq₀)
    (one_mul _) (one_mul _)
  inv_hom_id := cuspLevelMap_comp_eq_id I ((srcTower A K Ω I p m hp).I 1) q₀
    ((srcTower A K Ω I p m hp).q 1) hq₀I ((srcTower A K Ω I p m hp).q_mem 1)
    (1 : ℕ+).pos (1 : ℕ+).pos (oneEquiv (K := K) (Ω := Ω) p m).toRingHom
    (oneEquiv (K := K) (Ω := Ω) p m).symm.toRingHom
    (RingHom.ext fun x => (oneEquiv (K := K) (Ω := Ω) p m).symm_apply_apply x)
    (oneEquiv_le A K Ω I p m hp) (oneEquiv_symm_le A K Ω I p m hp hI) 1 1 (one_mul 1)
    (oneEquiv_q₀ A K Ω I p m hp q₀ hq₀) (oneEquiv_symm_q A K Ω I p m hp q₀ hq₀)
    (one_mul _) (one_mul _)

/-! ### Level `m`: base change of the cover over the ORIGINAL prescribed root `p` -/

theorem algebraMap_le_at (hm : 0 < m) :
    I.map (algebraMap A (Oring A K (rts p m Ω) m)) ≤ (srcTower A K Ω I p m hp).I ⟨m, hm⟩ :=
  le_radIdeal I _

theorem algebraMap_p_at (hm : 0 < m) :
    algebraMap A (Oring A K (rts p m Ω) m) p = (srcTower A K Ω I p m hp).q ⟨m, hm⟩ ^ 1 :=
  (srcTower_q_at A K Ω I p m hp hm).symm.trans (pow_one _).symm

/-- **Base-change projection at level `m`**: `towerCover m ⟶` the level-`m` cusp root cover
over the ORIGINAL `(A, I, p)` (node parameter the original prescribed root `p = q_m`). -/
def srcLevelRootBaseChange (hm : 0 < m) (hpI : p ∈ I) :
    ((srcTower A K Ω I p m hp).towerCover ⟨m, hm⟩).toLocallyRingedSpace ⟶
      (cuspRootChainCover A I p I.fg_of_isNoetherianRing hpI hm).toLocallyRingedSpace :=
  cuspLevelMap I ((srcTower A K Ω I p m hp).I ⟨m, hm⟩) (algebraMap A (Oring A K (rts p m Ω) m))
    (algebraMap_le_at A K Ω I p m hp hm) p ((srcTower A K Ω I p m hp).q ⟨m, hm⟩) 1
    (algebraMap_p_at A K Ω I p m hp hm) (one_mul _) hpI ((srcTower A K Ω I p m hp).q_mem ⟨m, hm⟩)
    hm hm

/-! ### The intrinsic `μ_N` of the source tower: descent and lift along the level maps -/

/-- Every `ζ' ∈ μ_{n'}(O_{K_{n'}})` descends: `ζ'^{n'/n}` is the image of an element of
`μ_n(O_{K_n})`. -/
theorem srcRootUnit_descent {n n' : ℕ+} (h : (n : ℕ) ∣ n') (ζ' : (srcTower A K Ω I p m hp).R n')
    (hζ' : ζ' ^ (n' : ℕ) = 1) :
    ∃ ζ : (srcTower A K Ω I p m hp).R n, ζ ^ (n : ℕ) = 1 ∧
      ζ' ^ ((n' : ℕ) / n) = (srcTower A K Ω I p m hp).φ n n' h ζ :=
  ⟨rootUnitDown n.pos h ζ' hζ', rootUnitDown_pow n.pos h ζ' hζ',
    (levelHom_rootUnitDown n.pos h ζ' hζ' (Kfield_le p m n.pos h n'.pos)).symm⟩

/-- Every `ζ ∈ μ_n(O_{K_n})` lifts to some `ζ' ∈ μ_{n'}(O_{K_{n'}})` with `ζ'^{n'/n} = ζ`. -/
theorem srcRootUnit_lift {n n' : ℕ+} (h : (n : ℕ) ∣ n') (ζ : (srcTower A K Ω I p m hp).R n)
    (hζ : ζ ^ (n : ℕ) = 1) :
    ∃ ζ' : (srcTower A K Ω I p m hp).R n', ζ' ^ (n' : ℕ) = 1 ∧
      ζ' ^ ((n' : ℕ) / n) = (srcTower A K Ω I p m hp).φ n n' h ζ :=
  rootUnitDown_surjective n.pos h n'.pos (Kfield_le p m n.pos h n'.pos) ζ hζ

end Generic

/-! ### Action compatibility transported to any coherent tower -/

namespace ConstTowerAction

variable (T : ConstTower.{u}) {n n' : ℕ+} (h : (n : ℕ) ∣ n')

include h in
theorem levelPos : 0 < (n' : ℕ) / n * n := by rw [Nat.div_mul_cancel h]; exact n'.pos

/-- **The tower level maps intertwine the geometric `μ` actions** on the node root algebras:
for `ζ ∈ μ_n(R_n)` and `ζ' ∈ μ_{n'}(R_{n'})` with `ζ'^{n'/n} = φ ζ` (as produced by
`srcRootUnit_descent` / `srcRootUnit_lift`), the node level map commutes with the actions. -/
theorem node_action (i : ℤ) (ζ : T.R n) (hζ : ζ ^ (n : ℕ) = 1) (ζ' : T.R n')
    (hζ' : ζ' ^ ((n' : ℕ) / n * n) = 1) (hk : ζ' ^ ((n' : ℕ) / n) = T.φ n n' h ζ) :
    (nodeLevelRoot (T.I n) (T.I n') (T.φ n n' h) (T.φ_le n n' h) (T.q n) (T.q n') ((n' : ℕ) / n)
        (T.φ_q n n' h) (T.q_mem n) (T.q_mem n') n.pos (levelPos h) i).comp
      (rootActionHom (nodeCoeff (T.R n) (T.I n) (T.q n) (T.q_mem n) n.pos i) n
        (algebraMap (T.R n) _ ζ) (by rw [← map_pow, hζ, map_one])) =
    (rootActionHom (nodeCoeff (T.R n') (T.I n') (T.q n') (T.q_mem n') (levelPos h) i)
        ((n' : ℕ) / n * n) (algebraMap (T.R n') _ ζ') (by rw [← map_pow, hζ', map_one])).comp
      (nodeLevelRoot (T.I n) (T.I n') (T.φ n n' h) (T.φ_le n n' h) (T.q n) (T.q n')
        ((n' : ℕ) / n) (T.φ_q n n' h) (T.q_mem n) (T.q_mem n') n.pos (levelPos h) i) :=
  nodeLevel_action _ _ _ _ _ _ _ _ _ _ _ _ i ζ hζ ζ' hζ' hk

end ConstTowerAction



/-! ### Specialization to the ORIGINAL data -/

namespace Actual

open NumberField ActualNativeTateBase ActualOriginalTateChain

variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- The original local field `K_w`. -/
abbrev Kw : Type u := Iut.completionAt D.Kt w

/-- ONE fixed algebraic closure of the original `K_w`. -/
abbrev Ωw : Type u := AlgebraicClosure (Kw D w)

instance kw_charZero : CharZero (Kw D w) :=
  charZero_of_injective_algebraMap (algebraMap D.Kt (Kw D w)).injective

theorem twoEll_pos : 0 < 2 * D.ℓ := Nat.mul_pos two_pos D.prime.ℓ_prime.pos

theorem parameter_pow_mem : parameter D w htwo hw ^ (2 * D.ℓ) ∈ maximalIdeal D w := by
  rw [parameter_pow]; exact tateParameter_mem D w hw

theorem maximalIdeal_isRadical : (maximalIdeal D w).IsRadical :=
  (IsLocalRing.maximalIdeal.isMaximal _).isPrime.isRadical

/-- **The actual source constant tower**: `O_{K_N}`, `K_N = K_w(μ_N, q^{1/N})` in one algebraic
closure of the ORIGINAL `K_w`, `q^{1/N}` the compatible system through the ORIGINAL prescribed
`2ℓ`-th root `parameter` of the ORIGINAL Tate parameter. -/
def actualTower : ConstTower.{u} :=
  srcTower (Integers D w) (Kw D w) (Ωw D w) (maximalIdeal D w) (parameter D w htwo hw) (2 * D.ℓ)
    (parameter_pow_mem D w htwo hw)

/-- At level `2ℓ` the node parameter is the ORIGINAL prescribed root. -/
theorem actualTower_q_twoEll :
    (actualTower D w htwo hw).q ⟨2 * D.ℓ, twoEll_pos D⟩ =
      algebraMap (Integers D w) (Oring (Integers D w) (Kw D w)
        (rts (parameter D w htwo hw) (2 * D.ℓ) (Ωw D w)) (2 * D.ℓ)) (parameter D w htwo hw) :=
  srcTower_q_at _ _ _ _ _ _ _ (twoEll_pos D)

/-- At level one, under the marking `O_{K_w} ≃ O_{K_1}`, the node parameter is the ORIGINAL Tate
parameter. -/
theorem actualTower_q_one :
    oneEquiv (K := Kw D w) (Ω := Ωw D w) (parameter D w htwo hw) (2 * D.ℓ)
        (tateParameter D w hw) = (actualTower D w htwo hw).q 1 := by
  rw [← parameter_pow D w htwo hw]; exact oneEquiv_q _ _

/-- **Level-one marking on the original data**: the level-one cover of the actual tower is the
cusp root cover over the ORIGINAL `(O_{K_w}, m_w, q)`. -/
def actualLevelOneIso :
    ((actualTower D w htwo hw).towerCover 1).toLocallyRingedSpace ≅
      (cuspRootChainCover (Integers D w) (maximalIdeal D w) (tateParameter D w hw)
        (maximalIdeal D w).fg_of_isNoetherianRing (tateParameter_mem D w hw)
        (1 : ℕ+).pos).toLocallyRingedSpace :=
  srcLevelOneIso _ _ _ _ _ _ _ (maximalIdeal_isRadical D w) _ (parameter_pow D w htwo hw)
    (tateParameter_mem D w hw)

/-- **Level `2ℓ` over the ORIGINAL prescribed root**: base-change projection from the actual
level-`2ℓ` cover to the cusp root cover over `(O_{K_w}, m_w, parameter)`. -/
def actualLevelTwoEllBaseChange :
    ((actualTower D w htwo hw).towerCover ⟨2 * D.ℓ, twoEll_pos D⟩).toLocallyRingedSpace ⟶
      (cuspRootChainCover (Integers D w) (maximalIdeal D w) (parameter D w htwo hw)
        (maximalIdeal D w).fg_of_isNoetherianRing (parameter_mem D w htwo hw)
        (twoEll_pos D)).toLocallyRingedSpace :=
  srcLevelRootBaseChange _ _ _ _ _ _ _ (twoEll_pos D) (parameter_mem D w htwo hw)

/-- **Adic hypothesis**: every actual level constant ring `O_{K_N}` is complete for its level
ideal (from the completeness of the ORIGINAL `O_{K_w}` and finiteness of `O_{K_N}` over it). -/
theorem actualTower_isAdicComplete (n : ℕ+) :
    IsAdicComplete ((actualTower D w htwo hw).I n) ((actualTower D w htwo hw).R n) :=
  Oring_isAdicComplete (maximalIdeal D w) _ (n : ℕ)

/-- **Integrality**: `O_{K_N}` is the integral closure of the ORIGINAL `O_{K_w}` in `K_N`. -/
theorem actualTower_integral (n : ℕ+) :
    IsIntegralClosure (Oring (Integers D w) (Kw D w)
        (rts (parameter D w htwo hw) (2 * D.ℓ) (Ωw D w)) n) (Integers D w)
      (Kfield (Kw D w) (rts (parameter D w htwo hw) (2 * D.ℓ) (Ωw D w)) n) :=
  integralClosure.isIntegralClosure _ _

/-- **Level `2ℓ` over the ORIGINAL source space**: the actual level-`2ℓ` cover maps to the
original root-parameter chain `sourceSpace` (base change, then the structure morphism of the
cusp root cover to the original inversion-glued chain). -/
def actualLevelTwoEll_toSourceSpace :
    ((actualTower D w htwo hw).towerCover ⟨2 * D.ℓ, twoEll_pos D⟩).toLocallyRingedSpace ⟶
      LocalSourceBindingFormalThetaDomain.sourceSpace D w htwo hw :=
  actualLevelTwoEllBaseChange D w htwo hw ≫
    GateARootChainToChain.cuspRootChainToChain (Integers D w) (maximalIdeal D w)
      (parameter D w htwo hw) (maximalIdeal D w).fg_of_isNoetherianRing
      (parameter_mem D w htwo hw) (twoEll_pos D)

/-- **Level one over the ORIGINAL chain**: the actual level-one cover maps (through the level-one
marking) to the original period-`q` inversion-glued chain `originalChain`. -/
def actualLevelOne_toOriginalChain :
    ((actualTower D w htwo hw).towerCover 1).toLocallyRingedSpace ⟶
      (originalChain D w hw).toLocallyRingedSpace :=
  (actualLevelOneIso D w htwo hw).hom ≫
    GateARootChainToChain.cuspRootChainToChain (Integers D w) (maximalIdeal D w)
      (tateParameter D w hw) (maximalIdeal D w).fg_of_isNoetherianRing
      (tateParameter_mem D w hw) (1 : ℕ+).pos

/-- Coherence of the actual tower's cover transitions (identity). -/
theorem actualTowerMap_refl (n : ℕ+) :
    (actualTower D w htwo hw).towerMap (dvd_refl (n : ℕ)) = 𝟙 _ :=
  towerMap_refl _ n

/-- Coherence of the actual tower's cover transitions (composition). -/
theorem actualTowerMap_trans {n m p : ℕ+} (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    (actualTower D w htwo hw).towerMap h₂ ≫ (actualTower D w htwo hw).towerMap h₁ =
      (actualTower D w htwo hw).towerMap (h₁.trans h₂) :=
  towerMap_trans _ h₁ h₂

end Actual

end Iut.SourceFaithful.GateASourceConstTower

#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualTower
#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualLevelOneIso
#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualLevelTwoEllBaseChange
#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualTowerMap_trans
#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualLevelTwoEll_toSourceSpace
#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualLevelOne_toOriginalChain
#print axioms Iut.SourceFaithful.GateASourceConstTower.Actual.actualTower_isAdicComplete
#print axioms Iut.SourceFaithful.GateASourceConstTower.srcRootUnit_lift
#print axioms Iut.SourceFaithful.GateASourceConstTower.ConstTowerAction.node_action
