# Lifting the Moore power at every prime

**Working proof, 10 December 2026.** For a prime p≥5 put N=p²+p+1, d=pN, t=p²+p,
K=(p+1)², m=p²+1. There is a homogeneous integral ternary form of degree d,
with reduction the p-th power of the product of all residue lines, whose
fixed divisor is divisible by p^K. The primes 2 and 3 have separate certificates.
The upper ceiling in ORDINARY-CEILING.md and the all-prime split bound in
RESULT.md consequently give prime-local exponents K and K−1 at these degrees.
Several internal reviews checked the coefficient and interpolation steps. Independent specialist review and full Lean formalization are pending.

## Charts and the correction criterion

Take one integral primitive linear lift L for each projective residue line,
and write H for their product. At each projective point x select a unit pivot
and representatives with pivot 1. Write the resulting integer lift as X₀.
Use chart variables z=(z₁,z₂) for displacements of the two other
coordinates, holding the pivot at 1. For an integral polynomial f on that chart,
write f(X₀+z)=Σ f_β z^β and set

    λ_α(f) = [Δ^α(f(X₀+pY))](0) / (p^|α| α!)
           = Σ_{β≥α} p^(|β|−|α|) S(β₁,α₁)S(β₂,α₂) f_β,

where α!=α₁!α₂! and S denotes Stirling numbers of the second kind.
These are integer linear functionals; modulo p they are exactly Taylor
coefficients at the residue point. Put w_α=|α|+v_p(α!). By integral
Newton interpolation the values on the entire integer chart X₀+pY
are divisible by p^K iff λ_α(f)≡0 modulo p^max(0,K−w_α) for every α.

Let R_x be the product of nonincident lines. In this chart the local target is

    P_x = R_x^p ∏_{L incident} (L^p − p^(p−1)L).

On each chart integer input all p+1 incident L are divisible by p;
each displayed packet is therefore divisible by p^(p+1) by Fermat.
Hence P_x is valid through precision K. The patch only uses its chart
polynomial. It can also be regarded as homogeneous after inserting the
(p−1)-st power of the pivot in the second term of each packet. With
G_x=−R_x^p Σ_{a incident} L_a ∏_{b incident,b≠a} L_b^p we have
P_x−H^p ≡ p^(p−1)G_x coefficientwise modulo p^(p+1), since 2(p−1)≥p+1.

A digit s is constrained at α if w_α+s<K. For n=|α|≥p²,
v_p(α!)≥floor(n/p)−1≥p−1. In particular constrained n≤m+1 at s=p−1,
n≤m at s=p, and n≤p² at all s≥p+1. For n=m and s=p the only constrained
indices have both coordinates <p² and the sum of their base-p units digits
equal to p+1: otherwise v_p(α!)≥p. In particular both units digits are ≥2.

## A binary polynomial and its first carry

For linear forms ℓ_a(Y,Z), one lift of every projective slope over F_p,
define Q=Σ_a ℓ_a ∏_{b≠a} ℓ_b^p of degree m. Then

1. modulo p its only possible nonzero coefficients have exponents (p²,1)
   and (1,p²);
2. coefficients with |α|=m and α₁ mod p + α₂ mod p = p+1 are zero modulo p².

Proof. A change in a lifted slope by p times a linear form changes Q modulo p²
only by p times a sum of linear forms multiplied by p-th powers modulo p. These
terms have low units-digit sum 1, so the second assertion is invariant.
Rescaling a slope by a unit rescales Q by a common unit (the p-th power of
the scale), plus a multiple of p times that slope times a p-th power. This
likewise preserves both assertions. Thus we may work over the p-adic integers
with the axes and the slopes 1−aT for the (p−1)-st roots of unity a,
dehomogenizing at Y=1, Z=T.

Write W=T^(p−1). The product of all slopes is T(1−W).
The two axes contribute (T+T^p)(1−W)^p to Q. For a nonzero slope put
S(V)=1+V+...+V^(p−2). Its term is T^p (1−aT)S(aT)^p.
Filtering exponents by summing over a, using
(1−V)S(V)^p=(1−V^(p−1))^p (1−V)^(1−p), gives the formal identity

    Q/T = (1−W)^p [1+W+(p−1)W Σ_{i≥0} b_i W^i],
    b_i = binom(p−2+i(p−1),p−2).

Let q_j be its coefficient of W^j; only 0≤j≤p+1 can occur by degree.
We have q₀=1 and q₁=−p+1+p−1=0. By symmetry under interchanging
coordinates for the reduction (the slopes permute and rescale by
residue units) q_p is proportional to q₁ reflected about total degree m:
more explicitly the exponent for j=p is 1+p(p−1), whose complement
is p, the exponent for j=1. The last possible exponents on the axes
are 1 and p². For 2≤j≤p−1 all b_i with 1≤i≤j−1 are divisible by p.
The contribution of b₀ at binomial index j−1 cancels modulo p² with
the W(1−W)^p term because 1+(p−1)=p and p divides binom(p,j−1).
All other middle binomial terms have two factors p, and therefore

    q_j ≡ (−1)^j binom(p,j) + (p−1)b_(j−1)    (mod p²).

Both (−1)^j binom(p,j)/p and b_(j−1)/p are −1/j modulo p. For the
second identity the numerator of b_(j−1) contains the multiple
(j−1)p and other residues −(j−2),...,−1 and 1,...,p−j−1; divide
by (p−2)! and use Wilson. Thus q_j≡0 modulo p². All exponents in the
chosen normalization have the form 1+j(p−1), and the bad units-digit
sum occurs only for 2≤j≤p−1. This proves both assertions. (In the
reduction, the binary polynomial is a scalar Dickson determinant.)

## The first two digits

Write L_a(X₀+z)=p b_a+ℓ_a(z) for incident lines (thus b_a is an integer).
Their tangent slopes give all projective directions once. Set R₀=R_x(X₀).
Write g_β for Taylor coefficients of G_x at X₀. Each product in G_x
has exactly m incident factors, counted with multiplicity, so
v_p(g_β)≥max(0,m−|β|). This also gives v_p(λ_α(G_x))≥m−n for n≤m.

Modulo p, the entire Taylor polynomial is −R_x(X₀+z)^p Q(z), since
all incident constants vanish. Its homogeneous component of degree m
is −R₀^p Q and its component of degree m+1 is zero, since the first
factor is a p-th power. At n=m the only mod-p monomials are the two
end terms of Q, with factorial valuation ≥p+1; their digits are
unconstrained. At n=m+1 all mod-p coefficients vanish. Together with
the divisibility at smaller n, this clears digit p−1 with no correction.

For n=m−1=p², the degree-n Taylor part of G_x modulo p² is

    −p R₀^p Σ_a b_a ∏_{b≠a} ℓ_b(z)^p .

Indeed a constant in a p-th power of an incident form contributes at
least p² when lowering its degree by one. Reduction of the normalized
Newton functional to order p² adds only the single-index downshifts
from degree m, multiplied by p binom(α_i+1,2). For the two end monomials
in the binary lemma these multipliers after dividing by p are binom(p²,2)
or binom(1,2), both zero modulo p. Thus the same expression gives
λ_α(G_x) modulo p² at n=m−1.

At n=m consider the digit-p constrained indices (both units digits ≥2).
The degree-m Taylor part of G_x modulo p² is −R₀^p Q(z), plus possibly
a linear part of R_x^p times the degree-(m−1) term of the incident product.
That incident term is divisible by p and the linear term of R_x^p is
divisible by p; higher contributions are also divisible by p². Hence
the bad coefficients vanish by the binary lemma. The Newton downshift
from m+1 vanishes modulo p² since that component vanishes modulo p.
At n≤m−2 the earlier divisibility already gives p². No n>m is
constrained at digit p.

For each residue line L choose an integral homogeneous polynomial S_L of
degree p with S_L(X₀)≡−b_L mod p at each of its p+1 points, using the
already fixed representative at each point. Arbitrary values can be prescribed:
binary homogeneous polynomials of degree p form a vector space of dimension p+1
and none but zero vanish on p+1 distinct projective points. Extend from the
line to the plane and lift coefficients. Define

    C = Σ_L (H/L)^p S_L,       F_* = H^p + p^p C.

Modulo p the Taylor expansion of C begins in degree ≥p² at each point.
Only incident L contribute in degree p², and the coefficient polynomial there
is precisely −R₀^p Σ_a b_a ∏_{b≠a}ℓ_b^p. C therefore supplies the digit-p
correction found above. At degree m its local expansion has no bad monomials:
every summand is a p-th power times a polynomial of degree ≤p, so the sum of
the base-p units digits of any monomial exponent pair is ≤p. This also holds
for λ mod p. Consequently at all charts and all indices

    λ_α(P_x−F_*) ≡ 0 mod p^min(p+1,max(0,K−w_α)).

## Arbitrary late digits by projective interpolation

Claim: arbitrary Taylor jets through order p² at all projective F_p points
are simultaneously realized by a homogeneous degree d form in the chosen
local frames. Here is an explicit triangular interpolation. Fix x.
The product R_x is nonzero at x and vanishes to order p at every other
projective point. For a desired local monomial of order 1≤j≤p², take
the corresponding product B of j linear forms through x, lifting the
axes of its chart. Select one factor L of B and one other point y on L.
The p lines through y other than L avoid x and cover every point off L.
Multiply their product, B, and R_x^p. This has multiplicity at least
p²+1 at every other point: on L there is the factor B, off L there
is at least one supplementary line. At x it starts with the desired
local monomial times a unit. Its degree is p³+p+j≤d. For the constant
monomial use R_x^p times two supplementary pencils based on distinct
lines through x, so that all other points are covered, at degree
p³+2p≤d. In every case use the pivot to raise the degree to d and scale
the leading coefficient. Match jets in ascending order; nothing changes
at any other point. See also [JET-SEPARATOR.md](JET-SEPARATOR.md).

For each integer s from p+1 to K−1, suppose all charts agree with target
through digits <s (indices unconstrained there need no agreement). For each
α with K−w_α>s prescribe at x the ordinary Taylor coefficient
p^(−s) λ_α(P_x−F) mod p. These are all of order at most p². All other
Taylor coefficients of orders ≤p² may be set to zero. Interpolate by the
claim, lift the result to an integral homogeneous degree-d form E and replace
F by F+p^s E. Since λ reduces to the Taylor coefficient modulo p, the
correction matches digit s. At the end F is universally divisible by p^K
on the selected charts and F≡H^p modulo p. Every p-primitive integer triple
can be scaled by a unit modulo p^K into such a chart, and homogeneity handles
triples divisible by p. Coefficient content is prime to p; divide by it for
a globally primitive integral witness.

This is a finite construction (line restrictions, binary interpolation and digit
corrections). It does not rely on extrapolating the observed p=5 and p=7
witnesses or on a generic-rank assertion. An executable paper-level reproduction
for arbitrary primes and a kernel-checked generalization would be distinct
verification steps.
