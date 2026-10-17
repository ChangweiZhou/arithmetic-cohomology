import RequestProject.Parshin.DepthTwoPacket.FiniteFacts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.DepthTwoPacket.Model

theorem pivot_span (p : Index) (c : Coeff) (i : Fin 3) : span p c (pivot p i)=coord c i := by
  fin_cases i <;> simp [span,pivot_identity]

theorem recovered_span (p : Index) (c : Coeff) : recover p (span p c)=c := by
  simp only [recover,pivot_span,encode_coord]

theorem span_injective (p : Index) : Function.Injective (span p) := by
  intro a b h
  have hh := congrArg (recover p) h
  simpa only [recovered_span] using hh

theorem span_card (p : Index) : (spanSet p).card=64 := by
  rw [spanSet,Finset.card_image_of_injective _ (span_injective p)]
  rfl

theorem membership (p : Index) (v : V) : v ∈ spanSet p ↔ member p v=true := by
  simp only [spanSet,Finset.mem_image,Finset.mem_univ,true_and,member,decide_eq_true_eq]
  constructor
  · rintro ⟨c,rfl⟩; rw [recovered_span]
  · intro h; exact ⟨recover p v,h⟩

theorem span_isotropic (p : Index) (c d : Coeff) : pair (span p c) (span p d)=0 := by
  have h00 := row_isotropy p 0 0
  have h01 := row_isotropy p 0 1
  have h02 := row_isotropy p 0 2
  have h10 := row_isotropy p 1 0
  have h11 := row_isotropy p 1 1
  have h12 := row_isotropy p 1 2
  have h20 := row_isotropy p 2 0
  have h21 := row_isotropy p 2 1
  have h22 := row_isotropy p 2 2
  dsimp [pair,span] at *
  linear_combination (coord c 0*coord d 0)*h00+(coord c 0*coord d 1)*h01+
    (coord c 0*coord d 2)*h02+(coord c 1*coord d 0)*h10+
    (coord c 1*coord d 1)*h11+(coord c 1*coord d 2)*h12+
    (coord c 2*coord d 0)*h20+(coord c 2*coord d 1)*h21+(coord c 2*coord d 2)*h22

theorem spanSet_isotropic (p : Index) : ∀ x ∈ spanSet p, ∀ y ∈ spanSet p, pair x y=0 := by
  intro x hx y hy
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hy
  exact span_isotropic p c d

theorem intersection_image_card {A B : Type*} [DecidableEq A] [DecidableEq B]
    (s : Finset B) (f : A → B) (u : Finset A) (hi : Function.Injective f) :
    (s ∩ u.image f).card=(u.filter (fun a => f a ∈ s)).card := by
  have he : s ∩ u.image f=(u.filter (fun a => f a ∈ s)).image f := by
    ext b
    simp only [Finset.mem_inter,Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨hb,⟨a,ha,rfl⟩⟩; exact ⟨a,⟨ha,hb⟩,rfl⟩
    · rintro ⟨a,⟨ha,hb⟩,rfl⟩; exact ⟨hb,⟨a,ha,rfl⟩⟩
  rw [he,Finset.card_image_of_injective _ hi]

theorem u_intersection_card (p : Index) : (spanSet p ∩ Uset).card=uCount p := by
  rw [Uset,intersection_image_card _ _ _ u_injective]
  simp only [uCount,membership]

theorem tail_intersection_card (p : Index) (b : Plane) :
    (spanSet p ∩ tailSet b).card=(Finset.univ.filter (fun z => member p (tail b z))).card := by
  rw [tailSet,intersection_image_card _ _ _ (tail_injective b)]
  simp only [membership]

/-- Coordinate recovery makes the free rank-three span an actual submodule. -/
def coeffAdd (a b : Coeff) : Coeff := code (coord a 0+coord b 0) (coord a 1+coord b 1) (coord a 2+coord b 2)
def coeffScale (a : ZMod 4) (b : Coeff) : Coeff := code (a*coord b 0) (a*coord b 1) (a*coord b 2)

theorem span_add (p : Index) (a b : Coeff) : span p (coeffAdd a b)=span p a+span p b := by
  funext i
  have hh := decode_code (coord a 0+coord b 0) (coord a 1+coord b 1) (coord a 2+coord b 2)
  simp only [span,coeffAdd,hh.1,hh.2.1,hh.2.2,Pi.add_apply]
  ring

theorem span_scale (p : Index) (a : ZMod 4) (b : Coeff) : span p (coeffScale a b)=a • span p b := by
  funext i
  have hh := decode_code (a*coord b 0) (a*coord b 1) (a*coord b 2)
  simp only [span,coeffScale,hh.1,hh.2.1,hh.2.2,Pi.smul_apply,smul_eq_mul]
  ring

def kernel (p : Index) : Submodule (ZMod 4) V where
  carrier := {v | ∃ c,span p c=v}
  add_mem' := by rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨coeffAdd a b,span_add p a b⟩
  zero_mem' := by refine ⟨0,?_⟩; funext i; simp [span,coord]
  smul_mem' := by rintro a x ⟨b,rfl⟩; exact ⟨coeffScale a b,span_scale p a b⟩

theorem kernel_set (p : Index) (x : V) : x ∈ kernel p ↔ x ∈ spanSet p := by
  simp [kernel,spanSet]
end ArithCoh.Parshin.DepthTwoPacket.Model
