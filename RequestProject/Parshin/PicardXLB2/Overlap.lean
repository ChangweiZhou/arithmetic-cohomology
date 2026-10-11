import RequestProject.Parshin.PicardXLB2.Syzygies

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB2
variable {R : Type*} [CommRing R]

def overlapH (alpha beta z : R) : R := z^2+alpha*z+beta

def tailToNode (p : Rˣ×Rˣ) : Rˣ×Rˣ :=
  (p.2^3*(p.1⁻¹)^2,p.1*(p.2⁻¹)^2)

def nodeToTail (p : Rˣ×Rˣ) : Rˣ×Rˣ :=
  ((p.1^2*p.2^3)⁻¹,(p.1*p.2^2)⁻¹)

lemma nodeToTail_tailToNode (p : Rˣ×Rˣ) : nodeToTail (tailToNode p)=p := by
  apply Prod.ext <;> simp only [nodeToTail,tailToNode] <;> apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_pow,ofMul_inv,ofMul_one] <;> abel

lemma tailToNode_nodeToTail (p : Rˣ×Rˣ) : tailToNode (nodeToTail p)=p := by
  apply Prod.ext <;> simp only [nodeToTail,tailToNode] <;> apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_pow,ofMul_inv,ofMul_one] <;> abel

/-- Actual overlap coordinates are units; no invertibility of s is imposed. -/
def TailOverlap (s alpha beta : R) :=
  {p : Rˣ×Rˣ // (p.2:R)^3=((p.1:R)^2-1)*overlapH alpha beta (s^3*(p.1:R))}

def NodeOverlap (s alpha beta : R) :=
  {p : Rˣ×Rˣ // (p.1:R)=
    (1-((p.1:R)^2*(p.2:R)^3)^2)*
    overlapH alpha beta (s^3*(↑((p.1^2*p.2^3)⁻¹):R))}

lemma tailToNode_equation (s alpha beta : R) (p : TailOverlap s alpha beta) :
    (tailToNode p.val).1.val=
      (1-((tailToNode p.val).1.val^2*(tailToNode p.val).2.val^3)^2)*
      overlapH alpha beta (s^3*(↑(((tailToNode p.val).1^2*(tailToNode p.val).2^3)⁻¹):R)) := by
  have hq : (tailToNode p.val).1^2*(tailToNode p.val).2^3=p.val.1⁻¹ := by
    dsimp [tailToNode];apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_pow,ofMul_inv,ofMul_one] <;> abel
  have hqR : (tailToNode p.val).1.val^2*(tailToNode p.val).2.val^3=(↑(p.val.1⁻¹):R) := by
    exact congrArg (fun x : Rˣ=>(x:R)) hq
  rw [hq,hqR,inv_inv]
  have hi : (↑(p.val.1⁻¹):R)^2*(p.val.1:R)^2=1 := by
    have h : (p.val.1⁻¹)^2*p.val.1^2=1 := by apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_pow,ofMul_inv,ofMul_one] <;> abel
    exact congrArg (fun x : Rˣ=>(x:R)) h
  change (p.val.2:R)^3*(↑(p.val.1⁻¹):R)^2=_
  linear_combination (↑(p.val.1⁻¹):R)^2*p.property +
    overlapH alpha beta (s^3*(p.val.1:R))*hi

lemma nodeToTail_equation (s alpha beta : R) (p : NodeOverlap s alpha beta) :
    (nodeToTail p.val).2.val^3=((nodeToTail p.val).1.val^2-1)*
      overlapH alpha beta (s^3*(nodeToTail p.val).1.val) := by
  have hy : (nodeToTail p.val).2^3=(nodeToTail p.val).1^2*p.val.1 := by
    dsimp [nodeToTail];apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_pow,ofMul_inv,ofMul_one] <;> abel
  have hyR : (nodeToTail p.val).2.val^3=(nodeToTail p.val).1.val^2*p.val.1.val :=
    congrArg (fun x : Rˣ=>(x:R)) hy
  have hi : (nodeToTail p.val).1.val^2*((p.val.1:R)^2*(p.val.2:R)^3)^2=1 := by
    have h : (nodeToTail p.val).1^2*(p.val.1^2*p.val.2^3)^2=1 := by
      dsimp [nodeToTail];apply Additive.ofMul.injective <;>
      simp only [ofMul_mul,ofMul_pow,ofMul_inv,ofMul_one] <;> abel
    exact congrArg (fun x : Rˣ=>(x:R)) h
  rw [hyR]
  dsimp only [nodeToTail] at hi ⊢
  linear_combination (↑((p.val.1^2*p.val.2^3)⁻¹):R)^2*p.property -
    overlapH alpha beta (s^3*(↑((p.val.1^2*p.val.2^3)⁻¹):R))*hi

/-- Mutually inverse tail/node overlap coordinates over every commutative ring,
including s=0. This is an equivalence of solution sets, not a scheme gluing
or a completed-local-ring normality theorem. -/
def overlapEquiv (s alpha beta : R) : TailOverlap s alpha beta ≃ NodeOverlap s alpha beta where
  toFun p := ⟨tailToNode p.val,tailToNode_equation s alpha beta p⟩
  invFun p := ⟨nodeToTail p.val,nodeToTail_equation s alpha beta p⟩
  left_inv p := by apply Subtype.ext;exact nodeToTail_tailToNode p.val
  right_inv p := by apply Subtype.ext;exact tailToNode_nodeToTail p.val

end ArithCoh.Parshin.PicardXLB2
