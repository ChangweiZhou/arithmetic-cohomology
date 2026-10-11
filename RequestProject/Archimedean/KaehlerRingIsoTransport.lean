import RequestProject.Archimedean.KaehlerBijectiveScalarMap

/-! The canonical Kähler comparison under a genuine algebra isomorphism is
linear over the final coordinate ring, with the inverse scalar action on the
original module. Its action on literal differentials is recorded. -/

noncomputable section
namespace ArithCoh.Archimedean
variable (k A B : Type*) [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B)

 def kaehlerRingIsoTransport :
    letI : Module B (KaehlerDifferential k A) :=
      Module.compHom (KaehlerDifferential k A) e.symm.toRingHom
    KaehlerDifferential k A ≃ₗ[B] KaehlerDifferential k B := by
  letI : Module B (KaehlerDifferential k A) :=
    Module.compHom (KaehlerDifferential k A) e.symm.toRingHom
  letI : Algebra A B := e.toRingHom.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R := k) (S := A) (A := B)
    (fun c => (e.commutes c).symm)
  let E := kaehlerEquivOfBijectiveAlgebraMap k A B e.bijective
  refine { E.toEquiv with map_add' := E.map_add, map_smul' := ?_ }
  intro b x
  change E (e.symm b • x) = b • E x
  rw [E.map_smul]
  change e (e.symm b) • E x = b • E x
  rw [e.apply_symm_apply]

 theorem kaehlerRingIsoTransport_D (a : A) :
    letI : Module B (KaehlerDifferential k A) :=
      Module.compHom (KaehlerDifferential k A) e.symm.toRingHom
    kaehlerRingIsoTransport k A B e (KaehlerDifferential.D k A a) =
      KaehlerDifferential.D k B (e a) := by
  letI : Algebra A B := e.toRingHom.toAlgebra
  letI := IsScalarTower.of_algebraMap_eq (R := k) (S := A) (A := B)
    (fun c => (e.commutes c).symm)
  exact kaehlerEquivOfBijectiveAlgebraMap_D k A B e.bijective a

end ArithCoh.Archimedean
