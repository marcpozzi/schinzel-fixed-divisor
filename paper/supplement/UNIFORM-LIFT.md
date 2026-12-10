# An unrestricted lift in every Moore degree (paper proof under review)

Let p≥3 be prime, N=p²+p+1, t=p(p+1), k=t+p, d=pN=p³+t. We construct a degree-d homogeneous integral form with nonzero reduction H^p and fixed divisor divisible by p^(k+1), where H is the product of all projective normal lines in three variables. All Teichmüller representatives in what follows need only be integer representatives modulo p². By homogeneity it suffices to work on affine charts with a chosen unit coordinate normalized to 1.

## 1. An average of p+1 optimal split forms

Identify the residue normal space with F_(p³), and the point space with its trace dual. For each of the p+1 lines in F_(p³)/F_p choose λ representing that line; multiplication by λ is T_λ. For every normal a choose an integral representative A_a. In product S_λ its packet has p factors

    A_(λ,a) + p[j] B_(λ,a),  j∈F_p,

where these are normal vectors, A_(λ,a)≡a, B_(λ,a)≡λa and [j] is the Teichmüller representative. For a given λ the only residue point on the line of a at which B_(λ,a) also vanishes is the unique x perpendicular to both a and λa. Choose and fix a normalized integer representative x0 of every projective point. Adjust A_(λ,a) by a multiple of p so that A_(λ,a)·x0=0 modulo p² at its unique exceptional point; this is one linear equation and x0 has a unit coordinate. All these choices are independent.

Conversely, at fixed x each of its p+1 incident normals a is exceptional for exactly one λ: λ↦Tr(λax) is a nonzero functional on F_(p³)/F_p when Tr(ax)=0. Thus the p+1 products realize every exceptional direction once. In S_λ at x there are t initial hits. In the p nonexceptional incident packets precisely one factor per packet survives modulo p²; the exceptional one may contribute zero or p. Consequently S_λ is everywhere divisible by p^k. The sum S of the p+1 products reduces to H^p, as their reductions agree.

## 2. The top two digits of the defect

Use the normalized chart at x, writing an input as x0 + p[Y] + p² Z, where the two free coordinates of Y,Z range over F_p, [Y] uses Teichmüller representatives, and both direction vectors have pivot coordinate zero. Let l_b denote the nonzero linear functional of the two chart variables corresponding to each incident normal b. They run through the p+1 binary slopes, up to scalar. Modulo p the defect S/p^k is, up to a common nonzero scalar,

    f_x(Y,Z) = Σ_a l_a(Y) ∏_(b≠a) (l_b(Z)+c_(a,b)(Y)).                 (1)

Here the summation indexes the exceptional normal a and hence λ. Nonincident packets contribute units independent of λ. In the exceptional packet all p normalized factors have the same residue l_a(Y), by the choice of A_(λ,a). Their product is l_a(Y)^p=l_a(Y). In a nonexceptional packet, dividing its p factors by p and the unique survivor by another p leaves p−1 unit residues whose product is −1, and the survivor is l_b(Z)+c_(a,b)(Y). These constants justify (1) including when the product is zero.

The coefficient function c_(a,b)(Y) has a representative of total degree at most p. If l_b=sY1+uY2, its degree-p mixed part is, independently of a,

    C_b(Y) = −Σ_(h=1)^(p−1) [binom(p,h)/p] (sY1)^h (uY2)^(p−h).        (2)

Indeed write A·x0/p=e and B·x0=v with v nonzero mod p. The surviving index j satisfies jv≡−e−l_b(Y) mod p. Its offset is (e+A·[Y]+[j]v)/p + j B·Y modulo p. Replacing each coefficient in the numerator by its Teichmüller digit introduces a polynomial of degree ≤1 after division (j is affine in Y). The term j B·Y has degree ≤2. The Teichmüller terms sum to [e]+[sY1]+[uY2]−[e+sY1+uY2]. Write W=[e]+[sY1]+[uY2]. Since [W mod p]≡W^p mod p², the mixed degree-p component of (W−W^p)/p is exactly (2); terms involving the constant digit have smaller degree. Odd p is used for the sign of [−v].

The homogeneous degree-p term in Z in (1) is D_Y P(Z), where D_Y denotes directional differentiation and P(Z)=∏_b l_b(Z). This binary Moore polynomial is proportional to Z1^p Z2−Z1 Z2^p; its derivative is Frobenius-linear in Z and reduces as a function to degree one.

The coefficient of degree p−1 in Z has Y-degree ≤p+1. Its bidegree (p+1,p−1) part is

    Σ_b C_b(Y) D_Y(P(Z)/l_b(Z)).                                       (3)

Scaling the individual slopes scales (3) by their common product, since (2) is homogeneous of degree p in the slope and scalars lie in F_p. Normalize the slopes as l_b=Z1+bZ2 for b∈F_p and l_∞=Z2. Then C_∞=0. For finite b,

    D_Y(P/l_b) = l_b^(p−2) (Z1Y2−Z2Y1)

up to the same scalar, by P=l_b^p Z2−l_b Z2^p. Expand (3) and sum b^j over F_p. The contributing index in the binomial expansion of l_b^(p−2) is h−1, because (p−h)+(h−1)=p−1. Its coefficient has constant value modulo p:

    [binom(p,h)/p] binom(p−2,h−1) ≡ 1 mod p.

The finite geometric series therefore telescopes against Z1Y2−Z2Y1. Expression (3) is a common scalar times

    Y1 Y2 ((Y2 Z1)^(p−1) − (Y1 Z2)^(p−1)).

Its Y-degree as a function is two, because Y_i^p=Y_i. Thus f_x admits a representative of Z-degree ≤p−1 whose coefficients at degree p−1 have total Y-degree ≤p. Lower Z degrees can have arbitrary Y coefficients.

## 3. Patching those defects independently

Use integral linear chart coordinates (U,B,C) with U(x0)=1, B(x0)=C(x0)=0, pivot U. On U=1 let B=p n1, C=p n2. Write n_i=y_i+p z_i in ordinary base-p digits. Changing from Teichmüller first digits translates the two second digits by functions of the first digits. This preserves the highest remaining Z-degree coefficients and so preserves both degree bounds above. Represent the defect over F_p in the Newton basis indexed by

    i=α1+pβ1, j=α2+pβ2, 0≤α_s,β_s<p.

By Lucas's theorem binom(n1,i)binom(n2,j) gives the product of the four corresponding digit-binomial functions. Triangular change of basis preserves total-degree bounds in Z; at total Z-degree p−1 the coefficients still have Y-degree ≤p. Hence only β1+β2≤p−2, or β1+β2=p−1 with α1+α2≤p, are required. The former allow α1+α2≤2p−2. In all cases i+j≤t.

For each basis term choose B or C associated with the larger of i,j, denoted V. Construct a separator of degree p³ by

    R = ∏_(a not incident at x) ∏_(h=0)^(p−1) (A_a + phV),

with linear-form notation. It is a unit at x. At any other residue point y, exactly p of its normal classes are incident (the one line through x and y is excluded), hence v_p(R)≥p². If V(y) is a unit each incident group contributes an additional hit, giving v_p(R)≥p²+p.

Homogenize the binomial product times p^k and R as

    R · U^(t−i−j) · prod_(h<i)(B−phU) · prod_(h<j)(C−phU)
       · p^E · unit,     E=k−(i+j)−(β1+β2).

Here v_p(i!)=β1 and v_p(j!)=β2. Choose an integral scalar representing the inverse unit parts of i!j! and of R(x0) modulo p, with the desired sign and coefficient. This degree-d form has exactly the prescribed local value after division by p^k and reduction mod p on the x chart. It vanishes mod p^(k+1) on every other chart:

* If β1+β2=p−1, E≥p+1 and max(i,j)≥p. At a point with V≠0 add the p²+p from R; at V=0 add p² from R plus at least max(i,j) from the V falling product. Both totals reach p²+2p+1.
* If β1+β2≤p−2, E≥p+4. For max(i,j)≥p the same reasoning applies. If max(i,j)<p then i+j≤2p−2, both β's vanish, and E≥p²+2. Adding the p² from R suffices for every p≥3.

Subtract the local corrections, summed over basis terms and projective points, from S. Every integer primitive at p now gives valuation ≥k+1. Each correction carries a positive power of p and cannot change the nonzero reduction H^p. For nonprimitive inputs homogeneity suffices. Dividing out the prime-to-p coefficient content gives a primitive integral form.

Together with the all-prime split exclusion, this gives a factor p in D/S at each prime in degree p(p²+p+1). The ternary ratio is therefore unbounded; the separate general upper argument sharpens the local unrestricted answer to exactly k+1. This is a new paper argument awaiting independent checks and formalization.

## Finite checks of this construction

The script `test_uniform_lift.py` uses integer split products and the ordinary
four-digit finite-difference transform; it does not use formula (1), (2), or
(3) to generate the defect. The high-degree coefficient assertions passed on
all 1,053, 19,375, 136,857 and 1,947,253 primitive projective charts and digit
combinations for primes 3, 5, 7 and 11. The second-layer degree p−1 and
first-layer degree p occurred respectively 44, 440, 1,857 and 12,642 times.
This checks that the sharp boundary in the correction lemma actually occurs.

`p3-patched.json` and `p5-patched.json` contain explicit integral split normals
and each chart's Newton coefficients as triples (i,j,c). The convention for
V is B if i≥j and C otherwise. For off-chart normals use the canonical
representatives with first nonzero coordinate 1. The coefficient unit is the
least nonnegative residue of c divided by R(x0) and the unit parts of i!j!.
`verify_patched.py` evaluates the entire corrected form for p=3 on the
11,480-point ternary simplex by modular integer polynomial multiplication,
including every off-chart contribution. The exact exponent rises from 15 to
16, attained at (1,1,3).

    python3 paper/supplement/test_uniform_lift.py --prime 11
    python3 paper/supplement/test_uniform_lift.py --prime 5 --output /tmp/degree155.json
    python3 paper/supplement/verify_patched.py

The mixed-carry coefficient identity in step 2 has a standalone Lean proof,
`SchinzelUniformLift.uniform_lift_carry` in
`Exploration/SchinzelUniformLiftCarry.lean`. Fresh replay prints exactly
`propext`, `Classical.choice` and `Quot.sound` for that lemma. The complete
uniform-lift argument above remains at paper-proof status.

For p=5 a second checker constructs the original polynomial term valuations
and unit residues directly on the three complete affine simplices (one for
each unit pivot), with no off-center exclusion shortcut. All 36,738 values
pass; (1,1,1) has exact valuation 36. This independently verifies the entire
degree-155 patched polynomial including the high-precision normalization
constants.

    python3 paper/supplement/check_patched_charts.py paper/supplement/p5-patched.json
