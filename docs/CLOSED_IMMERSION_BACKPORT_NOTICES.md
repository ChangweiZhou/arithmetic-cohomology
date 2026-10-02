# Mathlib backport provenance

The closed-immersion affine-module implementation contains scoped adaptations from
Mathlib commit `27726143a646b39b10712b9078ce7506744777b4`. The Mathlib pin itself is unchanged.
The original source is licensed under Apache License 2.0:
https://github.com/leanprover-community/mathlib4/blob/27726143a646b39b10712b9078ce7506744777b4/LICENSE

Original notices retained for the adapted source portions:

- `AlgebraicGeometry/Modules/Tilde.lean`: Copyright (c) 2024 Weihong Xu. All rights reserved.
  Authors: Kevin Buzzard, Johan Commelin, Amelia Livingston, Sophie Morel, Jujian Zhang,
  Weihong Xu, Andrew Yang, Brian Nugent
- `AlgebraicGeometry/Modules/Sheaf.lean`: Copyright (c) 2024 Joël Riou. All rights reserved.
  Authors: Joël Riou, Andrew Yang
- `Algebra/Category/ModuleCat/Sheaf/Quasicoherent.lean` and `PushforwardContinuous.lean`:
  Copyright (c) 2024 Joël Riou. All rights reserved. Author: Joël Riou
- `Algebra/Module/LocalizedModule/Basic.lean`: Copyright (c) 2022 Jujian Zhang.
  All rights reserved. Authors: Andrew Yang, Jujian Zhang
- `Algebra/Module/LocalizedModule/Away.lean`: Copyright (c) 2026 Christian Merten.
  All rights reserved. Author: Christian Merten
- `Topology/Sheaves/Over.lean`: Copyright (c) 2025 Joël Riou. All rights reserved.
  Author: Joël Riou
- `Topology/Sheaves/Module.lean`: Copyright (c) 2026 Andrew Yang. All rights reserved.
  Author: Andrew Yang

- `Topology/Sheaves/SheafCondition/Sites.lean`: Copyright (c) 2021 Justus Springer.
  All rights reserved. Author: Justus Springer
- `Topology/Sets/Opens.lean`: Copyright (c) 2017 Johannes Hölzl. All rights reserved.
  Authors: Johannes Hölzl, Mario Carneiro, Floris van Doorn
- `Topology/Sets/OpenCover.lean`: Copyright (c) 2025 David Loeffler. All rights reserved.
  Author: David Loeffler
- `Algebra/Category/ModuleCat/Localization.lean`: Copyright (c) 2025 Nailin Guan.
  All rights reserved. Author: Nailin Guan

The adaptations use the pinned repository's existing scheme, module-sheaf,
localization, and tilde constructions. Changes are compatibility backports and
additional finite-presentation, local-frame, and actual-chart arguments.
