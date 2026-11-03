import RequestProject.Deligne.SymmCanonGen
import RequestProject.Deligne.GenDivisor

/-!
# The general-divisor difference form with Deligne's graded symmetry (worker K)

* `degRel_step`: a divisor step `G : GDiv O B` with `rk V = v` gives `deg B = χ(B) − χ(O) = v`.
* `pairDetDiffGenDeg`: D3b-2's `pairDetDiffGen` (`GenDivisor`, l. 371–372) with `pairDetCommDeg`.
* `pairDetDiffGenDeg_eq`: `= pairDetDiffGen ≫ (−1)^{deg x deg 𝒪(D) + deg x deg 𝒪(E)}`;
  `pairDetDiffGenDeg_eq'`: the sign is `(−1)^{deg x · (d + e)}`, `d`, `e` the ranks of the divisor
  steps (`(−1)^{deg x · deg c}` since `deg c = d − e`).

General: two-chart curves over a nontrivial commutative ring.
-/

noncomputable section
open TensorProduct Module
universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1]

/-- A divisor step `O → B` of rank `v` gives `deg B = v` relative to `O`. -/
theorem degRel_step {O B : CBun R A0 A1} (G : GDiv O B) [Module.Finite R G.V]
    [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v) : O.degRel B = v := by
  rw [CBun.degRel, G.eulerChar_step hV, add_sub_cancel_left]

/-- **D3b-2's general difference form `⟨x, c⟩ ≅ N_D(x) ⊗ N_E(x)^{-1}` (`c ⊗ 𝒪(E) = 𝒪(D)`) with the
graded symmetry** in both swaps. -/
def pairDetDiffGenDeg {O x c xc OE xE OD xD : CBun R A0 A1}
    (EO : GDiv O OE) (Ex : GDiv x xE) (Ec : GDiv c OD) (Exc : GDiv xc xD)
    (DO : GDiv O OD) (Dx : GDiv x xD)
    [Module.Finite R EO.V] [Module.Projective R EO.V] [Module.Finite R Ex.V]
    [Module.Projective R Ex.V] [Module.Finite R Ec.V] [Module.Projective R Ec.V]
    [Module.Finite R Exc.V] [Module.Projective R Exc.V] [Module.Finite R DO.V]
    [Module.Projective R DO.V] [Module.Finite R Dx.V] [Module.Projective R Dx.V] {e d : ℕ}
    (hEO : HasRank (R := R) EO.V e) (hEx : HasRank (R := R) Ex.V e)
    (hEc : HasRank (R := R) Ec.V e) (hExc : HasRank (R := R) Exc.V e)
    (hDO : HasRank (R := R) DO.V d) (hDx : HasRank (R := R) Dx.V d)
    (mE : ⋀[R]^e Exc.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Ex.V ⊗[R] ⋀[R]^e Ec.V) :
    pairDet O x c xc ≃ₗ[R] (nDet EO Ex e →ₗ[R] nDet DO Dx d) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hEO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hEx)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDx)
  haveI : Module.Invertible R (nDet EO Ex e) := invertible_hom _ _
  haveI : Module.Invertible R (pairDet O x OE xE) := inferInstance
  (splitOff (pairDetAddGen EO Ex Ec Exc hEO hEx hEc hExc mE)).trans
    (LinearEquiv.arrowCongr
      ((pairDetCommDeg O x OE xE xE (LinearEquiv.refl R _)).trans (pairDetGDiv EO Ex hEO hEx))
      ((pairDetCommDeg O x OD xD xD (LinearEquiv.refl R _)).trans (pairDetGDiv DO Dx hDO hDx)))

/-- `pairDetDiffGenDeg = pairDetDiffGen ≫ (−1)^{deg x deg 𝒪(D) + deg x deg 𝒪(E)}`. -/
theorem pairDetDiffGenDeg_eq {O x c xc OE xE OD xD : CBun R A0 A1}
    (EO : GDiv O OE) (Ex : GDiv x xE) (Ec : GDiv c OD) (Exc : GDiv xc xD)
    (DO : GDiv O OD) (Dx : GDiv x xD)
    [Module.Finite R EO.V] [Module.Projective R EO.V] [Module.Finite R Ex.V]
    [Module.Projective R Ex.V] [Module.Finite R Ec.V] [Module.Projective R Ec.V]
    [Module.Finite R Exc.V] [Module.Projective R Exc.V] [Module.Finite R DO.V]
    [Module.Projective R DO.V] [Module.Finite R Dx.V] [Module.Projective R Dx.V] {e d : ℕ}
    (hEO : HasRank (R := R) EO.V e) (hEx : HasRank (R := R) Ex.V e)
    (hEc : HasRank (R := R) Ec.V e) (hExc : HasRank (R := R) Exc.V e)
    (hDO : HasRank (R := R) DO.V d) (hDx : HasRank (R := R) Dx.V d)
    (mE : ⋀[R]^e Exc.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Ex.V ⊗[R] ⋀[R]^e Ec.V) :
    pairDetDiffGenDeg EO Ex Ec Exc DO Dx hEO hEx hEc hExc hDO hDx mE =
      (pairDetDiffGen EO Ex Ec Exc DO Dx hEO hEx hEc hExc hDO hDx mE).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (O.degRel x * O.degRel OD + O.degRel x * O.degRel OE))) := by
  rw [negOne_mul_inv (R := R) (O.degRel x * O.degRel OE) (O.degRel x * O.degRel OD)]
  exact trans_arrowCongr_smul _ _ _ _ _ _ _

/-- The sign of `pairDetDiffGenDeg_eq` through the ranks: `(−1)^{deg x · (d + e)}`. -/
theorem pairDetDiffGenDeg_eq' {O x c xc OE xE OD xD : CBun R A0 A1}
    (EO : GDiv O OE) (Ex : GDiv x xE) (Ec : GDiv c OD) (Exc : GDiv xc xD)
    (DO : GDiv O OD) (Dx : GDiv x xD)
    [Module.Finite R EO.V] [Module.Projective R EO.V] [Module.Finite R Ex.V]
    [Module.Projective R Ex.V] [Module.Finite R Ec.V] [Module.Projective R Ec.V]
    [Module.Finite R Exc.V] [Module.Projective R Exc.V] [Module.Finite R DO.V]
    [Module.Projective R DO.V] [Module.Finite R Dx.V] [Module.Projective R Dx.V] {e d : ℕ}
    (hEO : HasRank (R := R) EO.V e) (hEx : HasRank (R := R) Ex.V e)
    (hEc : HasRank (R := R) Ec.V e) (hExc : HasRank (R := R) Exc.V e)
    (hDO : HasRank (R := R) DO.V d) (hDx : HasRank (R := R) Dx.V d)
    (mE : ⋀[R]^e Exc.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Ex.V ⊗[R] ⋀[R]^e Ec.V) :
    pairDetDiffGenDeg EO Ex Ec Exc DO Dx hEO hEx hEc hExc hDO hDx mE =
      (pairDetDiffGen EO Ex Ec Exc DO Dx hEO hEx hEc hExc hDO hDx mE).trans
        (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (O.degRel x * ((d : ℤ) + e)))) := by
  have hs : (-1 : Rˣ) ^ (O.degRel x * O.degRel OD + O.degRel x * O.degRel OE) =
      (-1 : Rˣ) ^ (O.degRel x * ((d : ℤ) + e)) := by
    rw [degRel_step DO hDO, degRel_step EO hEO, mul_add]
  rw [← hs]
  exact pairDetDiffGenDeg_eq EO Ex Ec Exc DO Dx hEO hEx hEc hExc hDO hDx mE

end ArithCoh.Deligne
