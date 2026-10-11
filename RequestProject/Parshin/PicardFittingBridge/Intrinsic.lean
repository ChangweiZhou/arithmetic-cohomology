import RequestProject.Parshin.PicardFittingBridge.Cotangent
import RequestProject.Parshin.PicardFittingBridge.Ideals
import Mathlib.RingTheory.Ideal.Colon
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardFittingBridge
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- Annihilators are intrinsic module invariants, unlike a specified
presentation determinant. This is not a definition of Fitting ideals. -/
theorem annihilator_transport {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M≃ₗ[R]N) :
    Module.annihilator R M=Module.annihilator R N := by
  ext a
  rw [Module.mem_annihilator,Module.mem_annihilator]
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [←e.map_smul,h,map_zero]
  · intro h x
    apply e.injective
    rw [e.map_smul,h,map_zero]

theorem section_annihilator (e : L≃ₗ[R]R) (u : Rˣ) (s : R) :
    Module.annihilator R (L⧸LinearMap.range (sectionEmbedding e ((u:R)*s^3)))=
      Ideal.span {s^3} := by
  rw [annihilator_transport (normalizedSectionQuotient e u s),Ideal.annihilator_quotient]

theorem cotangent_annihilator (s : R) (hs : ∀ r : R, s * r = 0 → r = 0) :
    Module.annihilator R
      (Mumford.NodeOmega R s⧸LinearMap.range (Mumford.nodeCanonicalMap R s))=
      Ideal.span {s} := by
  rw [annihilator_transport (cotangentCokernelEquiv s hs),Ideal.annihilator_quotient]

theorem residue_pair_annihilator (s : R) :
    Module.annihilator R (PicardXLH.ResiduePair s)=Ideal.span {s} := by
  ext a
  rw [Module.mem_annihilator]
  constructor
  · intro h
    have ha := congrFun (h (fun _ => (1:R⧸Ideal.span {s}))) (0:Fin 2)
    have hz : Ideal.Quotient.mk (Ideal.span {s}) a=0 := by simpa [Algebra.smul_def] using ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  · intro h y
    funext i
    have ha := Ideal.Quotient.eq_zero_iff_mem.mpr h
    change Ideal.Quotient.mk (Ideal.span {s}) a*y i=0
    rw [ha,zero_mul]

theorem petri_annihilator (s : R) :
    Module.annihilator R
      (PicardXLH.PetriCoordinates R⧸LinearMap.range (PicardXLH.petriMul s))=
      Ideal.span {s} := by
  rw [annihilator_transport (PicardXLH.petriCokernelEquiv s),residue_pair_annihilator]

/-- Genuine intrinsic ideal identity of these constructed modules. For the
specified Petri two-copy presentation, the squared annihilator equals its
zeroth determinantal ideal. General Fitting invariance remains unproved. -/
theorem intrinsic_factorization (e : L≃ₗ[R]R) (u : Rˣ) (s : R)
    (hs : ∀ r : R, s * r = 0 → r = 0) :
    Module.annihilator R (L⧸LinearMap.range (sectionEmbedding e ((u:R)*s^3)))=
      (Module.annihilator R
        (PicardXLH.PetriCoordinates R⧸LinearMap.range (PicardXLH.petriMul s)))^2*
      Module.annihilator R
        (Mumford.NodeOmega R s⧸LinearMap.range (Mumford.nodeCanonicalMap R s)) := by
  rw [section_annihilator,petri_annihilator,cotangent_annihilator s hs,pow_two,
    Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_mul_span_singleton]
  congr 1
  ring
end ArithCoh.Parshin.PicardFittingBridge
