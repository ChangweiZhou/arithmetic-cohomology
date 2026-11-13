module
public import RequestProject.PNSerreDuality.SystemComplex
public import FaltingsRelativeConcentratedTermsCompatibility
/-! Cech terms as the actual finite family of intersection-section modules. -/
@[expose] public section
noncomputable section
open ArithCoh.CechSys
namespace ArithCoh.PNSerre
universe u v w
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
variable (S : System.{u,v,w} ι R)
end ArithCoh.PNSerre
