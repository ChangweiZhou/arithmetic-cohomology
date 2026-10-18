# Checked actual complex-period coordinate metric

The literal map (x,y) -> x+(a+i*b)*y is constructed as a continuous
real-linear equivalence when b is nonzero. Its inverse is explicitly
(Re(z)-a*Im(z)/b, Im(z)/b), with both inverse identities proved.

The Euclidean squared norm pulled back from the complex plane is proved
to be x^2+2*a*x*y+(a^2+b^2)*y^2. The resulting displayed Gram matrix has
determinant b^2, and multiplication by the displayed inverse matrix
b^(-2)*[[a^2+b^2,-a],[-a,1]] gives the identity. Thus these coefficients
come from the actual coordinate map, rather than a stored metric premise.

The independent one-project-module producer and its ordinary-import audit
pass Lean 4.28.0 with four standard-only transitive axiom reports and two
square-period examples. Genuine no-build metadata checks precede the
producer and its exact-header audit. Hashes and bounded compiler evidence
are in `verification/jorgenson-flat-torus-metric-coordinates-20261012/`.

Quotient descent, the geometric area measure, smooth-domain comparison
with the constructed closed operator, and the Kronecker constant remain
separate gates. Only the exact accepted source hash supersedes the
historical candidate header.
