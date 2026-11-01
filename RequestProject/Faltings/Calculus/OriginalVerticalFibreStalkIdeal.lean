module

public import RequestProject.Faltings.Calculus.OriginalVerticalFibreStalkKernel
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! The incoming original surface-ideal germ comparison, specialized to
its actual structure-map and Cartier-divisor inputs. The ambient surface
stalk intersection quotient and its lengths remain separate. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]
  {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of (𝓞 K)))
  (E : RelEffCartierDivisor p)

/-- The genuine meeting-fibre ideal on E is the pullback of the
original vertical fibre ideal on X. This is an ideal-sheaf identity,
including the nonreduced fibres, derived from the actual pullbacks. -/
theorem originalVerticalFibreIdeal_comap
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    ((E.ι ≫ p).fiberι s).ker = (p.fiberι s).ker.comap E.ι := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  let j := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion j := isClosed_singleton_iff_isClosedImmersion.mp hs
  change (pullback.fst (E.ι ≫ p) j).ker = (pullback.fst p j).ker.comap E.ι
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j (E.ι ≫ p),
    Scheme.IdealSheafData.ker_fst_of_isClosedImmersion j p]
  exact Scheme.IdealSheafData.comap_comp j.ker E.ι p

/-- The literal native E_v stalk kernel is the germ image of the
original vertical ideal sheaf pulled back to E. No kernel identity,
local length, or ambient surface-stalk comparison is assumed. -/
theorem originalVerticalFibreStalk_kernel_verticalIdeal
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (z : (E.ι ≫ p).fiber ⟨v.asIdeal, v.isPrime⟩) :
    let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
    let j := (E.ι ≫ p).fiberι s
    let Utop : E.D.affineOpens := ⟨⊤, isAffineOpen_top E.D⟩
    RingHom.ker (j.stalkMap z).hom =
      (((p.fiberι s).ker.comap E.ι).ideal Utop).map
        (E.D.presheaf.germ ⊤ (j z) trivial).hom := by
  dsimp only
  let s : Spec (CommRingCat.of (𝓞 K)) := ⟨v.asIdeal, v.isPrime⟩
  let j := (E.ι ≫ p).fiberι s
  let Utop : E.D.affineOpens := ⟨⊤, isAffineOpen_top E.D⟩
  have hs : IsClosed ({s} : Set (Spec (CommRingCat.of (𝓞 K)))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr v.isMaximal
  letI : IsClosedImmersion ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s) :=
    isClosed_singleton_iff_isClosedImmersion.mp hs
  letI : IsClosedImmersion j := by
    change IsClosedImmersion (pullback.fst (E.ι ≫ p)
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField s))
    infer_instance
  have hTop : j.ker.ideal Utop = RingHom.ker j.appTop.hom := by
    simpa only [Utop] using (Scheme.Hom.ker_apply j Utop)
  have hSheaf : j.ker = (p.fiberι s).ker.comap E.ι :=
    originalVerticalFibreIdeal_comap p E v
  have hIdeal := congrArg (fun I : E.D.IdealSheafData => I.ideal Utop) hSheaf
  calc
    RingHom.ker (j.stalkMap z).hom =
        (RingHom.ker j.appTop.hom).map
          (E.D.presheaf.germ ⊤ (j z) trivial).hom :=
      closedImmersion_stalkMap_kernel_of_isAffine j z
    _ = (j.ker.ideal Utop).map
          (E.D.presheaf.germ ⊤ (j z) trivial).hom := by rw [hTop]
    _ = (((p.fiberι s).ker.comap E.ι).ideal Utop).map
          (E.D.presheaf.germ ⊤ (j z) trivial).hom := by
      exact congrArg (fun I : Ideal Γ(E.D, ⊤) =>
        I.map (E.D.presheaf.germ ⊤ (j z) trivial).hom) hIdeal

end ArithCoh.Faltings.Calculus

