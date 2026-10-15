import RequestProject.Parshin.IntrinsicDescent.Deck.Group
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Deck.G01
open Certificate
def pullV : Polynomial GQ := homogeneousPull Vcoeff (matrix 1 0) (matrix 1 1) (matrix 1 2) (matrix 1 3)
theorem preserves_parameter : (homogeneousPull Ncoeff (matrix 1 0) (matrix 1 1) (matrix 1 2) (matrix 1 3))^2*D=N^2*(homogeneousPull Dcoeff (matrix 1 0) (matrix 1 1) (matrix 1 2) (matrix 1 3)) := by
  unfold homogeneousPull N D
  rw [← poly_pow,← poly_pow,← poly_mul,← poly_mul]
  apply polynomial_eq
  decide +kernel
theorem preserves_source_root : (homogeneousPull Zncoeff (matrix 1 0) (matrix 1 1) (matrix 1 2) (matrix 1 3))*poly Zdcoeff=poly Zncoeff*(homogeneousPull Zdcoeff (matrix 1 0) (matrix 1 1) (matrix 1 2) (matrix 1 3)) := by
  unfold homogeneousPull
  rw [← poly_mul,← poly_mul]
  apply polynomial_eq
  decide +kernel
def bezoutU : Polynomial GQ := poly [⟨(-343910981147/56758987191168),0⟩,⟨(-504994888603/47299155992640),0⟩,⟨(-460290147553/37839324794112),0⟩,⟨(-7555718434609/567589871911680),0⟩,⟨(-1032202098691/189196623970560),0⟩,⟨(-47559245683/21021847107840),0⟩,⟨(808795349297/1135179743823360),0⟩,⟨(-15908568727/126131082647040),0⟩,⟨(2126432131/378393247941120),0⟩]
def bezoutW : Polynomial GQ := poly [⟨(2840662129/13792433887453824),0⟩,⟨(-664515899/6465203384743980),0⟩,⟨(-69842481061/413773016623614720),0⟩,⟨(-39623577787/413773016623614720),0⟩,⟨(42556955821/413773016623614720),0⟩,⟨(64720747163/413773016623614720),0⟩,⟨(74182699531/827546033247229440),0⟩,⟨(8749719689/275848677749076480),0⟩,⟨(875589701/275848677749076480),0⟩]
theorem contact_bezout : bezoutU*V+bezoutW*pullV=1 := by
  unfold bezoutU bezoutW V pullV homogeneousPull
  apply polynomial_bezout
  decide +kernel
theorem contact_coprime : IsCoprime V pullV := ⟨bezoutU,bezoutW,contact_bezout⟩
theorem contact_no_common {K : Type*} [CommRing K] [Nontrivial K] (φ : GQ →+* K) (x : K) : ¬(V.eval₂ φ x=0 ∧ pullV.eval₂ φ x=0) := bezout_no_common_root φ _ _ _ _ contact_bezout x
end ArithCoh.Parshin.IntrinsicDescent.Deck.G01
