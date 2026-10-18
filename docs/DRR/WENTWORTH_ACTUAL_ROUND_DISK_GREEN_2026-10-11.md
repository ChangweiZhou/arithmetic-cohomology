# Actual Euclidean annulus and disk Green formulas in Wentworth's normalization

Source: Wentworth (2008), §3, pp.343–344, https://www.math.umd.edu/~raw/papers/bose.pdf. This continues the actual log-polar geometry checkpoint 865cd62a and the genuine boundary-circle trace work.

## Domains and regularity

The field u is an actual real-valued globally C² function on the Cartesian plane ℝ × ℝ. Its gradient components and Laplacian are genuine Fréchet derivatives. This global smoothness is stronger than merely smoothness on a disk neighborhood; no extension theorem is claimed here.

`roundRadius(x,y) = sqrt(x²+y²)`. The annulus with logarithmic radii a,b has physical radii exp(a), exp(b); `roundDisk b` is the complete disk of radius exp(b). These are round Euclidean domains, not metric balls for the product norm on ℝ × ℝ. Area is actual product Lebesgue measure.

## Full annulus Green identity

`normalFlux_eq_shift` proves that the original periodic flux integral is independent of its angular starting point. `periodic_collar_green_shift` derives Green's formula on a full-period rectangle with arbitrary angular seam.

The actual image of [a,b] × (−π,π) under the logarithmic polar map is identified with the entire round annulus intersected with the ordinary polar-coordinate slit plane. Mathlib's established area-nullity of the negative-real slit removes this intersection from all area integrals. The open angular endpoints likewise change no product-area integral.

Using the checked actual Jacobian, energy and Laplacian transformations gives:

    ∫annulus (|∇u|² + u Δu) dA = flux(b) − flux(a).

For a genuinely Cartesian harmonic u on the annulus, the right side is its nonnegative actual Dirichlet energy. No boundary Green equation or positivity law is supplied as data.

## The inner-circle term is proved to vanish

`roundFlux` is the angular integral of u times its increasing-radius derivative, multiplied by the physical arc-length factor r. Compact-parameter integration proves that this expression is continuous in r, including r = 0. Its value at zero is zero because of the explicit radius factor.

The checked Cartesian/log-polar chain rule identifies this actual round-circle flux with the existing logarithmic collar flux. Thus smoothness of the original Cartesian field proves that the inner flux tends to zero as logarithmic radius tends to minus infinity. There is no assumed zero inner-flux boundary condition.

## Actual disk area exhaustion

The genuine annuli with inner logarithmic radii −n increase to the disk up to an area-null set. The round disk is compact via the actual complex-plane homeomorphism. Every continuous Cartesian integrand is therefore integrable there, and the proved monotone set-integral theorem gives convergence of its annulus integrals to its full-disk integral.

Taking limits in the actual annulus formula proves:

    ∫disk (|∇u|² + u Δu) dA = flux(b).

For a field harmonic on the disk, this is the actual disk Dirichlet-energy identity and its positivity consequence.

## Exact boundary L² attachment

`roundDiskTrace` is the actual boundary value of the Cartesian field, in the existing complex circle space H with probability Haar measure dθ/(2π). `roundDiskNormalTrace` reverses the already-proved exterior-domain inner-normal trace, giving the disk's increasing-radius outward orientation.

The precise pairing law is:

    (2π exp(b)) Re⟨value trace, disk normal trace⟩H = ∫disk (|∇u|² + u Δu) dA.

For harmonic u, the right side is its Dirichlet energy. Both the physical radius and probability-Haar normalization are explicit; the exterior cap's inner normal has the opposite sign.

## Verification and remaining gap

The focused local receipt binds ten sources, unchanged imported sources, exact successful logs and twenty-three direct standard-only axiom reports under the fixed Lean 4.28.0 / Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365 runtime. It is not a whole-repository or hosted-CI build.

This constructs the actual smooth disk side of Green subtraction. The compact exterior cap still requires an actual closed-surface scalar Green/PDE comparison and a compatible smooth extension/gluing construction. No cap-flux sign is inferred solely from this disk theorem. Arbitrary weak Sobolev boundary-value existence, the global exterior DtN map, determinant gluing, bosonization and arithmetic DRR remain separate steps.
