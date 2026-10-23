module

public import RequestProject.TwistGeneration.KernelLinearSequencesCore
public import RequestProject.BaseLinear.SchemeAction

/-! SINGLE-OWNER COMPATIBILITY FACADE.
The original full module and the existing Core module have byte-identical
contents after their import headers, including every data definition and
proof. Re-export the already compiled Core owner instead of declaring these
same public names twice. Retain SchemeAction to preserve the original full
module's public import surface. No mathematical object or theorem changes.
The original sources and accepted artifacts are preserved unchanged.
-/

