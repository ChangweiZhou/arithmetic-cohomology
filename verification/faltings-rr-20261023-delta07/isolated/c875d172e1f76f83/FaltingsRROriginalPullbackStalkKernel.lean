import FaltingsRRActualMeetingQuotientDonorPrefix

/-! Exact original pullback-stalk proof with the two closed
immersions abstracted before the original-prime application. It reuses the
existing affine germ/kernel/comap producers, not a new stalk construction. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Faltings.Calculus
open scoped Classical
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The existing two ideal-map rewrites are checked on abstract carriers. -/
private theorem actualRRMeeting_idealMapSquare
    {A B D E : Type*} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    (I : Ideal A) (f : A →+* B) (g : B →+* E)
    (u : A →+* D) (v : D →+* E) (h : g.comp f = v.comp u) :
    (I.map f).map g = (I.map u).map v := by
  rw [Ideal.map_map, Ideal.map_map, h]

/-- Only equality pasting; the actual ideals and maps are not reduced here. -/
private theorem actualRRMeeting_idealMapPaste
    {D E : Type*} [CommRing D] [CommRing E]
    (K L : Ideal E) (J I : Ideal D) (v : D →+* E)
    (hK : K = L) (hL : L = I.map v) (hJ : J = I) : K = J.map v :=
  hK.trans (hL.trans (congrArg (fun Q : Ideal D => Q.map v) hJ.symm))


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN ABSTRACT CLOSED IMMERSION PULLBACK STALK KERNEL"
  err.flush : IO Unit)

/-- The same affine-neighborhood proof, before substituting any original
prime carrier. No global affineness of the first source is needed. -/
theorem originalClosedImmersionPullback_firstStalkKernel
    {X P Q : Scheme.{0}} (ip : P ⟶ X) (iq : Q ⟶ X)
    [IsClosedImmersion ip] [IsClosedImmersion iq]
    (z : (pullback ip iq : Scheme))
    (hzq : iq (pullback.snd ip iq z) = ip (pullback.fst ip iq z)) :
    RingHom.ker ((pullback.fst ip iq).stalkMap z).hom =
      (hzq ▸ RingHom.ker (iq.stalkMap (pullback.snd ip iq z)).hom).map
        (ip.stalkMap (pullback.fst ip iq z)).hom := by
  let j := pullback.fst ip iq
  let x := j z
  let zq := pullback.snd ip iq z
  obtain ⟨U, hU, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show ip x ∈ (⊤ : X.Opens) from trivial)
  let V := ip ⁻¹ᵁ U
  have hj := closedImmersion_stalkMap_kernel_idealOn_affineOpen
    j V (hU.preimage ip) z hx
  rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    idealSheaf_comap_ideal_on_affinePreimage ip iq.ker U hU] at hj
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ABSTRACT STALK EXISTING AFFINE KERNEL AND COMAP APPLIED"
    err.flush
  have hnat : (P.presheaf.germ V x hx).hom.comp (ip.app U).hom =
      (ip.stalkMap x).hom.comp (X.presheaf.germ U (ip x) hx).hom := by
    ext a
    exact (Scheme.Hom.germ_stalkMap_apply ip U x hx a).symm
  have hmap := actualRRMeeting_idealMapSquare (iq.ker.ideal ⟨U, hU⟩)
    (ip.app U).hom (P.presheaf.germ V x hx).hom
    (X.presheaf.germ U (ip x) hx).hom (ip.stalkMap x).hom hnat
  have hkernel := closedImmersion_stalkKernel_germ_at_equal_point
    iq zq (ip x) hzq U hU hx
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "ABSTRACT STALK EXISTING NATURALITY AND SECOND GERM KERNEL APPLIED"
    err.flush
  have hpaste := actualRRMeeting_idealMapPaste
    (D := X.presheaf.stalk (ip x)) (E := P.presheaf.stalk x)
    _ _ _ _ (ip.stalkMap x).hom hj hmap hkernel
  exact hpaste

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.originalClosedImmersionPullback_firstStalkKernel
#print axioms ArithCoh.Faltings.RiemannRochConstruction.originalClosedImmersionPullback_firstStalkKernel
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRMeeting_idealMapSquare
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRMeeting_idealMapSquare
#check @ArithCoh.Faltings.RiemannRochConstruction.actualRRMeeting_idealMapPaste
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRMeeting_idealMapPaste
