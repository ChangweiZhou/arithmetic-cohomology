import RequestProject.Parshin.DepthTwoPacket.Packet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model

def binaryCoord (b : Fin 8) (i : Fin 3) : ZMod 4 := (b.val/2^i.val%2:ℕ)
def binaryCoeff (b : Fin 8) : Coeff := code (binaryCoord b 0) (binaryCoord b 1) (binaryCoord b 2)
def truncate (c : Coeff) : Fin 8 := Fin.ofNat 8
  (c.val%2+2*(c.val/4%2)+4*(c.val/16%2))
def halfCoeff (c : Coeff) : Coeff := code ((coord c 0).val/2:ℕ) ((coord c 1).val/2:ℕ) ((coord c 2).val/2:ℕ)
def doubleSpan (p : Index) (b : Fin 8) : V := (2:ZMod 4) • span p (binaryCoeff b)
def firstStep (p : Index) : Finset V := (spanSet p).image (fun v => (2:ZMod 4) • v)

theorem double_coordinates : ∀ c i, (2:ZMod 4)*coord c i=2*coord (binaryCoeff (truncate c)) i := by decide +kernel
theorem truncate_binary : ∀ b, truncate (binaryCoeff b)=b := by decide +kernel
theorem binary_double_injective : ∀ a b : Fin 8,
    (∀ i : Fin 3, (2:ZMod 4)*coord (binaryCoeff a) i=2*coord (binaryCoeff b) i) → a=b := by decide +kernel

theorem double_span_truncate (p : Index) (c : Coeff) : (2:ZMod 4) • span p c=doubleSpan p (truncate c) := by
  funext k
  dsimp [doubleSpan,span]
  have h0 := double_coordinates c 0
  have h1 := double_coordinates c 1
  have h2 := double_coordinates c 2
  change (2:ZMod 4)*(coord c 0*rows p 0 k+coord c 1*rows p 1 k+coord c 2*rows p 2 k)=_
  linear_combination rows p 0 k*h0+rows p 1 k*h1+rows p 2 k*h2

theorem doubleSpan_injective (p : Index) : Function.Injective (doubleSpan p) := by
  intro a b h
  apply binary_double_injective a b
  intro i
  have hh := congrFun h (pivot p i)
  simpa only [doubleSpan,Pi.smul_apply,smul_eq_mul,pivot_span] using hh

theorem firstStep_image (p : Index) : firstStep p=Finset.univ.image (doubleSpan p) := by
  rw [firstStep,spanSet,Finset.image_image]
  ext v
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,rfl⟩; exact ⟨truncate c,(double_span_truncate p c).symm⟩
  · rintro ⟨b,rfl⟩; exact ⟨binaryCoeff b,rfl⟩

theorem firstStep_card (p : Index) : (firstStep p).card=8 := by
  rw [firstStep_image,Finset.card_image_of_injective _ (doubleSpan_injective p)]
  rfl

theorem module_two (v : V) : (2:ZMod 4) • v=v+v := by
  funext i
  change (2:ZMod 4)*v i=v i+v i
  ring

theorem u_zero : (0:V) ∈ Uset := by decide +kernel
theorem u_add : ∀ a b : Fin 16, u a+u b ∈ Uset := by decide +kernel

theorem order_two_set {s : Finset V} (hc : s.card=2) (hzero : (0:V) ∈ s)
    (hadd : ∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) (v : V) (hv : v ∈ s) :
    (2:ZMod 4) • v=0 := by
  by_cases h0 : v=0
  · simp [h0]
  have hsub : ({0,v}:Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact hzero
    · exact hv
  have he : ({0,v}:Finset V)=s := Finset.eq_of_subset_of_card_le hsub (by rw [hc]; simp [Ne.symm h0])
  have hh := hadd v hv v hv
  rw [← he] at hh
  simp only [Finset.mem_insert,Finset.mem_singleton] at hh
  rw [module_two]
  rcases hh with hh|hh
  · exact hh
  · have hv0 : v=0 := add_left_cancel (show v+v=v+0 by simpa using hh)
    exact False.elim (h0 hv0)

theorem even_coeff_half : ∀ c : Coeff, (∀ i : Fin 3, (2:ZMod 4)*coord c i=0) →
    ∀ i, (2:ZMod 4)*coord (halfCoeff c) i=coord c i := by decide +kernel

theorem fixed_intersection_lifts (p : Index) (z : Fin 16) (hz : member p (u z)=true) :
    (2:ZMod 4) • span p (halfCoeff (recover p (u z)))=u z := by
  have hv : u z ∈ spanSet p := (membership p _).mpr hz
  have hu : u z ∈ Uset := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have hc : (spanSet p ∩ Uset).card=2 := by rw [u_intersection_card]; exact u_counts p
  have hzero : (0:V) ∈ spanSet p ∩ Uset := by
    apply Finset.mem_inter.mpr
    exact ⟨(kernel_set p 0).mp (kernel p).zero_mem,u_zero⟩
  have hadd : ∀ x ∈ spanSet p ∩ Uset, ∀ y ∈ spanSet p ∩ Uset, x+y ∈ spanSet p ∩ Uset := by
    intro x hx y hy
    obtain ⟨hxk,hxu⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyk,hyu⟩ := Finset.mem_inter.mp hy
    apply Finset.mem_inter.mpr
    refine ⟨(kernel_set p _).mp ((kernel p).add_mem ((kernel_set p _).mpr hxk) ((kernel_set p _).mpr hyk)),?_⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hxu
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hyu
    exact u_add a b
  have ht := order_two_set hc hzero hadd (u z) (Finset.mem_inter.mpr ⟨hv,hu⟩)
  have he : span p (recover p (u z))=u z := of_decide_eq_true hz
  have ha : ∀ i : Fin 3, (2:ZMod 4)*coord (recover p (u z)) i=0 := by
    intro i
    have hh := congrFun ht (pivot p i)
    rw [← he] at hh
    simpa only [Pi.smul_apply,smul_eq_mul,pivot_span,Pi.zero_apply] using hh
  have hh := even_coeff_half (recover p (u z)) ha
  calc
    (2:ZMod 4) • span p (halfCoeff (recover p (u z)))=span p (recover p (u z)) := by
      funext k
      change (2:ZMod 4)*(coord (halfCoeff (recover p (u z))) 0*rows p 0 k+
        coord (halfCoeff (recover p (u z))) 1*rows p 1 k+
        coord (halfCoeff (recover p (u z))) 2*rows p 2 k)=_
      dsimp [span]
      linear_combination rows p 0 k*hh 0+rows p 1 k*hh 1+rows p 2 k*hh 2
    _=u z := he

theorem firstStep_subset (p : Index) : firstStep p ⊆ spanSet p := by
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  apply (kernel_set _ _).mp
  exact (kernel p).smul_mem 2 ((kernel_set _ _).mpr hw)

theorem firstStep_fixed_intersection (p : Index) : firstStep p ∩ Uset=spanSet p ∩ Uset := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨hk,hu⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨firstStep_subset p hk,hu⟩
  · intro v hv
    obtain ⟨hK,hU⟩ := Finset.mem_inter.mp hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hU
    apply Finset.mem_inter.mpr
    refine ⟨Finset.mem_image.mpr ⟨span p (halfCoeff (recover p (u z))),?_,?_⟩,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩⟩
    · exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · exact fixed_intersection_lifts p z ((membership p _).mp hK)
end ArithCoh.Parshin.DepthTwoPacket.Model
