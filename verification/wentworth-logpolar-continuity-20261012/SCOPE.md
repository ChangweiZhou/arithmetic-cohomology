# Strong continuity of actual logarithmic L2 transport

Four exact checks passed under official Lean 4.28.0, 6500 MiB and 180 seconds per source, with seven ordinary recursive reports using only propext, Classical.choice and Quot.sound.

The scalar operator is the literal logarithmic pullback on the original real L2 equivalence classes. Its representative agrees almost everywhere with composition, it is real-linear, and its norm on a chart with t at least a is bounded by exp(-a). Consequently strong convergence of the original data implies strong convergence of the actual pullbacks.

The gradient operator is the pair given by the literal logarithmic differential on arbitrary Cartesian L2 fields. It preserves the proved representatives and has product-norm bound two, hence is Lipschitz and strongly continuous. This factor only compares the product maximum norm to the quadratic energy norm; the preceding energy identity itself remains exact.

The exact union is 19 project sources: four newly checked sources and 15 unchanged published prerequisites, plus three build configuration files. These concrete maps now transport the common original smooth approximation. The original real-plane smooth-test identification and weak-limit integration-by-parts attachment still need checks before claiming the nonlinear weak chain rule. Boundary reflection, geometric boundary regularity, the H1 graph core and the major determinant/bosonization endpoints remain open.
