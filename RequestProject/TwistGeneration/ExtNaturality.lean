module

public import RequestProject.BaseLinear.CechNaturality

/-! Reuse the existing checked naturality theorem for Mathlib's actual extension class.
No extension class, connecting map, or cohomology theory is redefined here. -/
@[expose] public section

namespace ArithCoh.TwistGeneration

export ArithCoh.SheafCoh (extClass_naturality)

end ArithCoh.TwistGeneration
