import RequestProject.Parshin.IntrinsicDescent.Deck.Group
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Deck.G04
open Certificate
def pullV : Polynomial GQ := homogeneousPull Vcoeff (matrix 4 0) (matrix 4 1) (matrix 4 2) (matrix 4 3)
theorem preserves_parameter : (homogeneousPull Ncoeff (matrix 4 0) (matrix 4 1) (matrix 4 2) (matrix 4 3))^2*D=N^2*(homogeneousPull Dcoeff (matrix 4 0) (matrix 4 1) (matrix 4 2) (matrix 4 3)) := by
  unfold homogeneousPull N D
  rw [← poly_pow,← poly_pow,← poly_mul,← poly_mul]
  apply polynomial_eq
  decide +kernel
theorem preserves_source_root : (homogeneousPull Zncoeff (matrix 4 0) (matrix 4 1) (matrix 4 2) (matrix 4 3))*poly Zdcoeff=poly Zncoeff*(homogeneousPull Zdcoeff (matrix 4 0) (matrix 4 1) (matrix 4 2) (matrix 4 3)) := by
  unfold homogeneousPull
  rw [← poly_mul,← poly_mul]
  apply polynomial_eq
  decide +kernel
def bezoutU : Polynomial GQ := poly [⟨(-5917700086442879/103136975014119840),(-1174056045582323/103136975014119840)⟩,⟨(3369718802838833/103136975014119840),(1708195598393033/103136975014119840)⟩,⟨(-16221388791383437/206273950028239680),(33805426802747639/206273950028239680)⟩,⟨(1339229186999351/103136975014119840),(156228008335349/10313697501411984)⟩,⟨(44421545179661519/825095800112958720),(82644842367246317/825095800112958720)⟩,⟨(4823025309161273/412547900056479360),(-12461464890585671/825095800112958720)⟩,⟨(20530101726127499/825095800112958720),(-2010905586889469/412547900056479360)⟩,⟨(-322821489766133/206273950028239680),(-441470329187479/103136975014119840)⟩,⟨(-45798289261991/412547900056479360),(71704076429791/412547900056479360)⟩]
def bezoutW : Polynomial GQ := poly [⟨(-121210290471152/261065468004490845),(-1152677223343952/783196404013472535)⟩,⟨(264009898740544/783196404013472535),(466182837969920/469917842408083521)⟩,⟨(8961841510480/52213093600898169),(2559094449179368/2349589212040417605)⟩,⟨(5987874462440/156639280802694507),(1682887842373204/2349589212040417605)⟩,⟨(-9085477850086/17404364533632723),(-2819306551908746/2349589212040417605)⟩,⟨(-158990047381876/261065468004490845),(-146671963118296/87021822668163615)⟩,⟨(-263076171767606/783196404013472535),(-462186817270078/469917842408083521)⟩,⟨(-97444229716396/783196404013472535),(-287295876858362/783196404013472535)⟩,⟨(-3325990720073/261065468004490845),(-88064738151313/2349589212040417605)⟩]
theorem contact_bezout : bezoutU*V+bezoutW*pullV=1 := by
  unfold bezoutU bezoutW V pullV homogeneousPull
  apply polynomial_bezout
  decide +kernel
theorem contact_coprime : IsCoprime V pullV := ⟨bezoutU,bezoutW,contact_bezout⟩
theorem contact_no_common {K : Type*} [CommRing K] [Nontrivial K] (φ : GQ →+* K) (x : K) : ¬(V.eval₂ φ x=0 ∧ pullV.eval₂ φ x=0) := bezout_no_common_root φ _ _ _ _ contact_bezout x
end ArithCoh.Parshin.IntrinsicDescent.Deck.G04
