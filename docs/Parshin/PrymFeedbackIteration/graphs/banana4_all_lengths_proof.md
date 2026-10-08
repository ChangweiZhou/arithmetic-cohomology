# All-positive-length sign on the rational four-edge banana cone

Written proof with exact checks, not Lean; graph sign is not an analytic Quillen anomaly formula.

Let Gamma have two rational vertices joined by four parallel edges with lengths ell_1,...,ell_4>0, L=sum ell_i, and r=(sum_i1/ell_i)^(-1). The base has genus3, canonical weights2 at both vertices, tau_base=L/12-r/3, theta_base=8r, epsilon_base=2L/9+4r/9.

The actual maximal mod-two admissible cover has G=A direct-sum B with A and B of rank3. Each normalization-component image is A of order8; each nonzero edge inertia has order2. There are eight genus-one components over each base vertex, sixteen cover vertices total, and32 lifts over each of the four edges, each length ell_i/2. The local genus1 follows Riemann-Hurwitz for a degree8 cover of the four-punctured rational component with inertia2 at each puncture. The resulting graph is connected by the three independent B voltages. It has128edges,b1=113,weighted genus129. Its canonical weights are16 at each vertex, equal to the local degree8 times the base weight2.

Only characters trivial on A appear as vertex functions. Seven nontrivial B characters give signed two-vertex conductance blocks. Each block corresponds to an unordered nontrivial partition S | S^c of the four edges, with total conductances C_S,C_Sc. Its matrix and inverse are

M=[[C_S+C_Sc,-C_S+C_Sc],[-C_S+C_Sc,C_S+C_Sc]],
M^(-1)=(1/(4 C_S C_Sc))*[[C_S+C_Sc,C_S-C_Sc],[C_S-C_Sc,C_S+C_Sc]].

This is an explicit solved finite Poisson witness, not a postulated resistance formula. Put h_S=1/C_S. The diagonal sum F, common to both vertices, equals

F=(1/4) sum_{empty != S != all four} h_S.

For each edge e, put J_e=sum_{proper nonempty S containing e}h_S and H_e=r+J_e. Character orthogonality gives actual cover edge resistance R_e=H_e/64. The effective-resistance gradient Parseval identity and the same edge-interpolation integral as in the tripod calculation give

tau_cover=(r+4F)/256 + (1/768)sum_e(32 ell_e-H_e)^2/ell_e,
theta_cover=512r+2048F,
delta_cover=16L.

(The theta identity also follows immediately from K_cover=p^*K_base and the cancellation of every nontrivial cross-character term.) Consequently

T=(delta+epsilon)_cover-64(delta+epsilon)_base
  =[1536 tau_cover+3072F-10240r-24080L]/387.

The reciprocal-conductance trial-flow bound gives h_S<=sum_{e in S}ell_e/|S|^2. Summing separately over subsets of sizes1,2,3 yields

F <= (1/4)(L+3L/4+L/3)=25L/48.

Also h_S<=ell_e whenever e in S, and r<=ell_e. There are seven proper subsets containing e, so 0<H_e<=8ell_e. Therefore (32ell_e-H_e)^2<=1024ell_e^2 and

tau_cover <=(r+4F)/256+4L/3.

Substitution in the exact T identity gives

T <=[-22032L+3096F-10234r]/387
  <=-(40839/774)L-(10234/387)r <0.

This proves negativity for every positive length vector on the four-edge banana cone, without expanding a high-degree four-variable rational numerator. At equal base lengths1, direct network inversion and Fourier evaluation agree: tau_cover=1609/384,theta_cover=13184/3,epsilon_cover=13028/387,T=-86044/387.

The signed two-vertex inverse, subset-conductance estimates, and exact scalar identity are small formalization targets. Identification of the finite character Green kernel and tau integral with the actual cover network must be included before calling the final sign an unconditional Lean graph theorem. A geometric stable-cover producer and intrinsic Quillen transfer remain further steps.
