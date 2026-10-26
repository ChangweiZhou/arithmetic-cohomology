module
public import RequestProject.PNSerreDuality.SystemComplex
public import FaltingsRRSystemComplexMapCompatibility
/-! Maps of the existing Cech systems induce actual chain maps. -/
@[expose] public section
noncomputable section
open CategoryTheory ArithCoh.CechSys
namespace ArithCoh.PNSerre
universe u v w
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
variable (S T : System.{u,v,w} ι R)
namespace CechSystemMap
variable {S T} (f : CechSystemMap S T)
end CechSystemMap
end ArithCoh.PNSerre
