// Compile from the repository root with:
// typst compile --root . paper/note.typ
#set document(title: "An unbounded gap between fixed divisors of forms and products of linear forms", author: "Marcos Pozzi")
#set page(paper: "us-letter", margin: (x: 1.03in, top: .86in, bottom: .79in), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.6pt, lang: "en")
#set par(justify: true, leading: .62em, spacing: .72em)
#set math.equation(block: true, supplement: none)
#show heading.where(level: 1): it => block(above: .85em, below: .45em)[#text(size: 13pt, weight: "bold", it.body)]
#let lemma(n, name) = [*#n* #h(.15em) _(#name)._]
#let sch = "https://doi.org/10.7146/math.scand.a-17104"
#let prev = "https://doi.org/10.5802/cml.54"
#let family = "supplement/"
#pdf.attach("/Newton-lift.md", read(family + "UNIVERSAL-LIFT.md", encoding: none), mime-type: "text/markdown", description: "Full coefficient and lifting argument for primes at least five")
#for (path, desc) in (
  ("UNIFORM-LIFT.md", "Independent proof using an average of split forms"),
  ("JET-SEPARATOR.md", "Explicit simultaneous Taylor interpolation"),
  ("JET-INTERPOLATION.md", "Residual-line proof of simultaneous Taylor interpolation"),
) {
  pdf.attach("/" + path, read(family + path, encoding: none), mime-type: "text/markdown", description: desc)
}
#let small-data = read("supplement/degree39.json").trim()
#let small-code = ```python
from math import gcd

def dyadic(x, y, z):
    A, B, C = x+y+z, x*y+x*z+y*z, x*y*z
    U = A*B-C
    return A*U*(A*C*C*U-24*A**7*C+160*B**5-168*A*A*B**4
        +26*A**4*C*C+160*A**6*B*B+2*A**3*B*B*C-8*A**5*B*C)

def triadic(x, y, z):
    total = 0
    for a,b,c,h in terms:
        total += h*(x**a*(y**b*z**c-y**c*z**b)
                  + x**b*(y**c*z**a-y**a*z**c)
                  + x**c*(y**a*z**b-y**b*z**a))
    return total

for p,d,k,F in [(2,14,9,dyadic), (3,39,16,triadic)]:
    g = p**(k+1)
    for x in range(d+1):
        for y in range(d+1-x):
            for z in range(d+1-x-y):
                g = gcd(g, F(x,y,z))
    assert g == p**k
    print(p,d,k)
assert gcd(*(h for a,b,c,h in terms)) == 1
assert all(a < b < c and a+b+c == 39 for a,b,c,h in terms)
assert len({(a,b,c) for a,b,c,h in terms}) == len(terms)
```
#pdf.attach("/small-prime-check.py.txt", bytes("terms = " + small-data + "\n" + small-code.text + "\n"), mime-type: "text/plain", description: "Self-contained Python 3 finite-difference certificates for primes two and three")

#align(center)[#text(19pt)[An unbounded gap between fixed divisors of forms\ and products of linear forms] #v(3pt)
#text(size: 13pt)[Marcos Pozzi] #v(1pt)
#text(size: 10pt)[Research note · 10 December 2026]]
#v(5pt)
#block(inset: (x: 1.8em))[*Abstract.* A product of integral linear forms can lose an arbitrarily large factor in the maximal fixed divisor, even in three variables. For each prime $p$ we give a degree at which the two extremal $p$-adic valuations differ by exactly one. The split obstruction comes from lifting lines of a finite projective plane. The unrestricted construction patches local polynomials across its points. A Lean 4 formalization verifies the unbounded ratio in every fixed rank of at least three.]

= 1. The extremal problem
For an integral homogeneous polynomial $F$ in $r$ variables let $delta(F)$ be the gcd of all values $F(x)$ for $x in ZZ^r$. Write $D_(d,r)$ for the greatest fixed divisor in degree $d$ among forms with coefficient gcd one, and $D^1_(d,r)$ for the corresponding maximum among products of integral linear forms. Schinzel asked whether these two integers always agree [1, 2]. His primewise combination lemma identifies their valuations with the separate local maxima and gives $D^1_(d,r) divides D_(d,r)$ [1, Lemma 3].

#lemma("Theorem 1", "ternary prime gaps") _For every prime $p$, set $d=p(p^2+p+1)$. Then_
$ v_p (D_(d,3))=(p+1)^2, quad v_p (D^1_(d,3))=(p+1)^2-1. $
_In particular the quotient $D_(d,3) \/ D^1_(d,3)$ is an integer divisible by $p$ exactly once. It is unbounded as $d$ ranges over the positive integers._

Indeed the quotient is at least $p$, and $root(3,d)=p(1+o(1))$ along these degrees. Other primes may divide the same quotient. The first four instances are
#align(center)[#table(columns: 5, align: (c, r) => if c == 0 {left} else {center}, stroke: none, inset: (x: 11pt, y: 2.5pt),
  table.hline(stroke: .5pt), [Prime $p$], [2], [3], [5], [7],
  [Degree $d$], [14], [39], [155], [399],
  [Unrestricted exponent], [9], [16], [36], [64],
  [Split exponent], [8], [15], [35], [63], table.hline(stroke: .5pt))]
#v(1pt)
#lemma("Corollary 2", "any number of variables") _Theorem 1 holds with $3$ replaced by any $r>=3$._ For $r>=4$ the number $(p^r-1)/(p-1)$ of projective hyperplanes exceeds $d$. Some hyperplane therefore fails to divide any given nonzero degree-$d$ reduction. Restricting the form to that hyperplane by an integral parametrization preserves a $p$-unit coefficient and can only increase its fixed-divisor valuation. A product of linear forms remains split under restriction. In the other direction one may add an unused variable, so both maxima agree in successive ranks. Removing prime-to-$p$ coefficient contents preserves the valuation.

Langlois computed the unrestricted exponent nine at degree fourteen and reported the split exponent eight in a search over projective line lifts [3, Table 5.4 and §7.2.2]. Her tables for odd primes stop below degrees $39$, $155$, and $399$. Later work develops algorithms for unrestricted forms [4] and constructions of split forms by projective covers [5]. Theorem 1 treats this comparison at every prime. The unrestricted construction for $p>=5$ is outlined in §4 with its coefficient proof in the Appendix. Section 5 describes the finite certificates at $2$ and $3$.

= 2. The unrestricted upper bound
Set $N=p^2+p+1$, $t=p(p+1)$ and $K=(p+1)^2$, so $d=p N$. The projective plane over $bb(F)_p$ has $N$ points and $N$ lines, with $p+1$ points on each line. Let $F$ be a ternary form with a $p$-unit coefficient. Among the residue lines some line has multiplicity $m<=p$ as a factor of $overline(F)$, by degree counting. After an integral shear and a permutation put this line at $X=0$ and write $F=sum_i X^i f_i (Y,Z)$. Set
$ b=min_i (i+v_p ("content"(f_i))) <= m. $
After dividing $F(p U,Y,Z)$ by $p^b$, its reduction is a nonzero polynomial in $U$ of degree at most $b$ over $bb(F)_p (Y,Z)$. The $p^2$ expressions $u Y+v Z$, for $u,v in bb(F)_p$, are distinct. One is a nonroot since $b<=p<p^2$. Lift $u,v$ to integers. Restriction to $X=p(u Y+v Z)$ gives a binary form with coefficient content of valuation exactly $b$. Every integer value of this restriction is a value of $F$. Schinzel’s binary formula [1, Corollary 1] gives
$ v_p (delta(F)) <= b + v_p ((p floor(d/(p+1)))!) <= p+v_p ((p^3)!) = K. $
If equality holds, each residue line has multiplicity at least $p$ by this argument. Their product $H$ has degree $N$, so $overline(F)$ is a nonzero scalar multiple of $H^p$. This identifies the residue polynomial from which the construction in §4 starts.

= 3. The split obstruction
Suppose a primitive product of $d$ linear forms always has valuation at least $K$. Fix a nonzero residue point and call a factor a hit at level $j$ if its value is divisible by $p^j$. Each current hit survives on precisely $1/p$ of the lifts to the next level. If there are $h$ hits, some lift retains at most $floor(h/p)$. Thus $h<=t-1$ at the first level would allow at most $(t-1)+p+1=K-1$ hits in total. All points need at least $t$ first hits. Counting incidences gives $d(p+1)=N t$, hence equality everywhere. Summing on any one line gives $(p+1)t=d+p m$ for its multiplicity $m$. Every line occurs $p$ times.

Fix a projective point $x$ and hold one unit coordinate equal to one. Its lifts modulo $p^2$ form an affine plane. Each of the $p+1$ directions has $p$ factors, distributed among its parallel lines with nonnegative integer weights of sum $p$. Let $M$ be the weight at a point of this plane. If $M<p$, one more lift misses all surviving factors and gives fewer than $K$ hits. If $M=p$, these $p$ surviving factors must cover the next affine plane, forcing their lines there to be parallel and distinct. In particular they came from just one direction. The average of $M$ is $p+1$.

If $M$ is constant, the weights in every direction are one. Indeed, summing over any line of weight $w$ gives $p(p+1)=p w+p^2$. If $M$ varies, it takes the value $p$ somewhere. There a single line has weight $p$. On a parallel line of weight zero, the other directions give $p^2$ incidences. Thus each of its $p$ points has weight exactly $p$, contributed by one direction. Every positive-weight line of the other directions meets this zero line, so all positive weights are $p$. The $p+1$ selected lines cover the plane and concur. To see this, fix one selected line. The remaining $p$ lines have precisely enough places to cover its complement, hence their pairwise intersections must all lie on the fixed line.

Call the projective points at which the second pattern occurs _concentrated_. On a residue line, choose two of its $p$ normals and normalize at the same unit coordinate. If some pair differs modulo $p^2$, its difference divided by $p$ cuts that line in one point. Indeed its pivot entry is zero, so its nonzero reduction cannot be a scalar multiple of the original normal. The two offsets agree there and differ elsewhere. The two patterns above imply that exactly this point is concentrated. If all normals agree modulo $p^2$, every point of the line is concentrated.

The concentrated set therefore meets each line in one or all points. It has at least two points, since one point misses some line. Their joining line is wholly concentrated. Its normalized normals agree modulo $p^2$. The difference of two of them, divided by $p^2$, vanishes at some point $x$ of the line. Over $x$, choose a lift on the selected affine line of this group away from the common intersection. Exactly these $p$ factors survive. The chosen pair gives identical next-level equations, so the survivors cannot cover the next plane. An integer lift has valuation $t+p=K-1$, as required for the contradiction.

_Attainment._ Choose a linear operator $T$ on $bb(F)_p^3$ with irreducible cubic characteristic polynomial. For each projective normal $a$ use $p$ integral lifts of the normals $a+j p T(a)$, $0<=j<p$, using fixed integer representatives for $a$ and $T(a)$. At a nonzero residue point $x$ there are $t$ initial hits. Among the $p+1$ incident groups exactly one also satisfies $T(a) dot x=0$, since $x$ and $T^top x$ are independent. In each of the other $p$ groups precisely one factor survives the next level. This yields $t+p=K-1$ hits. Homogeneity treats inputs divisible by $p$, and removing prime-to-$p$ contents preserves the bound.

= 4. Lifting the unrestricted form
Assume $p>=5$. Fix integral linear lifts of all residue lines and again let $H$ denote their product. At each point $x$ choose an integral representative $X_0$ normalized at one unit coordinate. On its chart write $R_x$ for the product of the nonincident lines. On the affine chart with pivot coordinate equal to one, the following polynomial has valuation at least $K$ everywhere on the chart of inputs congruent to $X_0$ modulo $p$:
$ P_x = R_x^p product_(x in L) (L^p-p^(p-1)L). $
Indeed each incident $L$ equals $p a$ there, and $a^p-a$ is divisible by $p$. It remains to fit these different local targets with a single form of degree $d$.

For a two-variable chart displacement $z$, write $f_beta$ for the coefficient of $z^beta$ in $f(X_0+z)$. The normalized Newton coefficient
$ lambda_alpha (f)= (Delta^alpha [f(X_0+p Y)](0))/(p^(|alpha|) alpha!), quad w_alpha=|alpha|+v_p (alpha!), $
is integral and reduces to $f_alpha$ modulo $p$. Integer-valued binomial interpolation shows that $p^K$ divides every chart value exactly when $p^(max(0,K-w_alpha))$ divides each $lambda_alpha (f)$. This criterion prescribes a finite set of congruences.

_The critical digits._ Write an incident line locally as $L=p b_L+ell_L (z)$ and put $m=p^2+1$. For the $p+1$ binary slopes, the polynomial
$ Q=sum_(a) ell_a product_(b!=a) ell_b^p $
has degree $m$. Modulo $p$ its support is contained in the two end terms $z_1^(p^2)z_2$ and $z_1 z_2^(p^2)$. Moreover its coefficients at exponents whose two least base-$p$ digits sum to $p+1$ are divisible by $p^2$. This second divisibility is needed to pass the next digit. The Appendix proves it by summing over the $(p-1)$st roots of unity and computing the relevant binomial coefficients modulo $p^2$.

On each residue line $L$ interpolate a homogeneous form $S_L$ of degree $p$ with values $-b_L$ modulo $p$ at the chosen representatives $X_0$ of its $p+1$ points, then extend to the plane. The binary slope calculation applied to the first two correction digits gives
$ F_* = H^p+p^p sum_L (H/L)^p S_L, $
whose normalized Newton coefficients agree with those of $P_x$ modulo $p^(min(p+1,max(0,K-w_alpha)))$ in every chart. The Appendix derives this congruence, including the change from Taylor to Newton coefficients.

_Later digits._ At a correction digit $s>=p+1$ we need only multi-indices with $s+w_alpha<K$. All have $|alpha|<=p^2$ by Legendre’s formula. Arbitrary Taylor coefficients to that order can be fitted independently at all projective points in degree $d$. Indeed $R_x^p$ has order $p^2$ at every other residue point. For a desired local monomial of positive degree $j<=p^2$, take its product of $j$ line equations through $x$ and choose a factor $L$. From a second point on $L$ take all $p$ other lines through that point. Their product covers every point off $L$. Together these factors give order $p^2+1$ away from $x$, at degree $p^3+j+p<=d$. For a constant use two such pencils from distinct lines through $x$. Fill the remaining degree with the pivot, then fit monomials in increasing order. Since $lambda_alpha$ reduces to the Taylor coefficient, adding $p^s$ times an interpolant corrects each digit successively up to $K-1$. The resulting form reduces to $H^p$, so its coefficient content is prime to $p$. Dividing out that content gives the claimed primitive form.

= 5. Certificates and formal verification
For $p=2$ and $p=3$ the attached file #raw("small-prime-check.py.txt") specifies integral forms in degrees $14$ and $39$. It evaluates each on all nonnegative triples with coordinate sum at most the degree. Their gcd, truncated at $p^(K+1)$, is exactly $p^K$ in both cases. The simplex determines all Newton coefficients by integral finite differences, which extends divisibility to every integer triple. In the dyadic polynomial the coefficients of $x^11 y^3$ and $x^8 y^4 z^2$ are $160$ and $157161$, which are coprime. The triadic polynomial is a sum of alternants with disjoint monomial supports and a coefficient one. Hence these are primitive witnesses. Together with §§2–4 this gives Theorem 1.

_Symmetric forms._ The degree-fourteen witness is symmetric in its three variables and attains exponent nine, answering Langlois’s question [3, §6.4]. At odd primes the situation reverses: equality in §2 forces the reduction to be a nonzero multiple of $H^p$. The Moore determinant with column exponents $1,p,p^2$ equals $H$ up to a scalar, since it vanishes identically on every residue line and has degree $N$. A transposition negates its $p$th power, ruling out symmetric extremizers in odd characteristic.

#block(inset: (left: .8em), stroke: (left: .7pt + gray))[
  _Supplementary material._ The #link("https://github.com/marcpozzi/schinzel-fixed-divisor/tree/ddc68089203d6a073225f63ef904cd251d90e7e4/paper/supplement")[proof files and witness data] accompany the note. The PDF also includes the executable small-prime certificate and an independent construction by averaging split forms.
]
#v(3pt)
_Formal verification._ For $d=p(p^2+p+1)$ and every $r>=3$, Lean 4 verifies $p D^1_(d,r) <= D_(d,r)$ and hence unboundedness. The formal proof constructs an unrestricted witness at exponent $(p+1)^2$ and excludes that exponent for split forms. The reverse bounds giving the two exact valuations follow from the binary restriction in §2 and the split construction in §3. In Lean 4.36.0 the declarations #raw("schinzel_all_prime_ratio_bound") and #raw("schinzel_unbounded_ratio") establish the ratio bound and its unboundedness consequence. The #link("https://github.com/marcpozzi/schinzel-fixed-divisor/tree/ddc68089203d6a073225f63ef904cd251d90e7e4")[archived proof revision] gives the sources and build instructions.

_Acknowledgment._ OpenAI Codex assisted with the search, computations, proofs and exposition. Google Gemini assisted with the Lean formalization of the infinite family.

#v(6pt)
= Appendix. The first two correction digits

We give the coefficient calculation used in §4. Throughout $p>=5$, $m=p^2+1$, and the two components of a multi-index are nonnegative. A digit $s$ needs correction only at indices with $s+w_alpha<K$. For $n=|alpha|>=p^2$, Legendre's formula gives $v_p (alpha!)>=floor(n/p)-1$. Thus $n<=m+1$ at digit $p-1$, $n<=m$ at digit $p$, and $n<=p^2$ thereafter. At digit $p$ the constrained indices of order $m$ have both components below $p^2$ and units digits summing to $p+1$.

_Binary slopes._ Let $Q$ be the slope sum of §4. Changing one integral slope by $p$ times a linear form changes $Q$ modulo $p^2$ by $p$ times a linear form times a $p$th power modulo $p$. Such monomials have units digits summing to one. Rescaling a slope by a unit changes $Q$ by a common unit factor and an error of this same shape, by Fermat's theorem. We can therefore use the two axes and the slopes $1-a T$, where $a$ runs through the $(p-1)$st roots of unity in the $p$-adic integers and the first coordinate is set to one. Put $W=T^(p-1)$. The product of the slopes is $T(1-W)$. In $Q$, the axes contribute $(T+T^p)(1-W)^p$ and each remaining slope contributes $T^p (1-a T)(1+a T+dots+(a T)^(p-2))^p$. Summing over the roots of unity extracts powers divisible by $p-1$, giving
$ Q/T=(1-W)^p (1+W+(p-1) W sum_(i>=0) b_i W^i), quad b_i=binom(p-2+i(p-1),p-2). $
The coefficients of $W^0$ and $W^1$ are one and zero. For $2<=j<=p-1$ the coefficient of $W^j$ modulo $p^2$ reduces to
$ (-1)^j binom(p,j)+(p-1)b_(j-1). $
Indeed $b_i$ is divisible by $p$ for $1<=i<=j-1$ and the two contributions at binomial index $j-1$ have combined multiplier $p$. After division by $p$, both $(-1)^j binom(p,j)$ and $b_(j-1)$ give $-1/j$ modulo $p$. For the latter, the numerator of the binomial product contains $(j-1)p$ and the other residues $-(j-2),dots,-1$ and $1,dots,p-j-1$; cancellation against $(p-2)!$ gives the stated value. Thus these coefficients vanish modulo $p^2$. They are precisely the potentially occurring monomials whose units digits sum to $p+1$. Interchanging the axes modulo $p$ exchanges the exponents for $j=1$ and $j=p$ up to a unit. Hence modulo $p$ only the two end monomials of §4 remain.

_Chart coefficients._ Set $G=-R_x^p sum_a L_a product_(b!=a) L_b^p$, summing over incident lines. Then $P_x-H^p equiv p^(p-1)G mod p^(p+1)$ since $2(p-1)>=p+1$. Each summand of $G$ contains $m$ incident factors counting repeats, so its Taylor coefficient of order $n<m$ is divisible by $p^(m-n)$. The same holds for the normalized Newton coefficient: explicitly, if $f_beta$ denotes the Taylor coefficient and $S(i,j)$ a Stirling number of the second kind, then
$ lambda_alpha (f)=sum_(beta>=alpha) p^(|beta|-|alpha|) S(beta_1,alpha_1) S(beta_2,alpha_2) f_beta. $
Here the inequality on indices is componentwise. Modulo $p$ the degree-$m$ Taylor part of $G$ is $-R_x (X_0)^p Q$, and the degree-$(m+1)$ part vanishes because the nonincident factor is a $p$th power. The end monomials of $Q$ have factorial valuation at least $p+1$. This clears every constrained coefficient at digit $p-1$.

At order $m-1$, the Taylor part of $G$ modulo $p^2$ is
$ -p R_x (X_0)^p sum_a b_a product_(b!=a) ell_b^p. $
Only the singleton incident factor can supply a constant at this precision. The Newton correction from degree $m$ multiplies each end term by $p binom(p^2,2)$ or $p binom(1,2)$, both zero modulo $p^2$. At order $m$, the only contribution modulo $p^2$ on constrained indices comes from $-R_x (X_0)^p Q$ and is zero by the binary calculation. Indeed, the linear part of $R_x^p$ and the degree-$(m-1)$ incident part each carry a factor $p$. The Newton correction from order $m+1$ also vanishes. Lower orders already carry $p^2$.

Finally put $C=sum_L (H/L)^p S_L$. Its first possible Taylor terms at $x$ have degree $p^2=m-1$. By interpolation on the incident lines they equal the displayed degree-$(m-1)$ part of $G$ divided by $p$, modulo $p$. At degree $m$ a monomial in a $p$th power times $S_L$ has units digits summing to at most $p$, because $S_L$ has degree at most $p$. Thus adding $p^p C$ supplies exactly the missing digit, with no change at any other constrained index. The interpolation for subsequent digits in §4 completes the construction.

= References
#let ref(body) = block(above: 4pt, below: 4pt, body)
#ref[[1] A. Schinzel, #link(sch)[On fixed divisors of forms in many variables, I]. _Mathematica Scandinavica_ *114* (2014), 161–184.]
#ref[[2] D. Prasad, K. Rajkumar and A. S. Reddy, #link(prev)[A survey on fixed divisors]. _Confluentes Mathematici_ *11* (2019), 29–52. See Conjecture 4.3.]
#ref[[3] M.-A. B. Langlois, #link("https://dalspaceb.library.dal.ca/server/api/core/bitstreams/ea45572f-8798-4067-bd24-1e2728c12617/content")[Homogeneous Integer-Valued Polynomials of Three Variables]. PhD thesis, Dalhousie University, 2018. See Table 5.4, §§6.3–6.4 and §7.2.2.]
#ref[[4] M.-A. B. Langlois, #link("https://doi.org/10.1016/j.jalgebra.2020.04.014")[Algorithms for computing bases for 3-variable homogeneous integer-valued polynomials]. _Journal of Algebra_ *559* (2020), 712–725.]
#ref[[5] M. MacDonald, #link("https://doi.org/10.1007/978-3-031-28847-0_18")[Building three-variable homogeneous integer-valued polynomials using generalized projective planes]. In _Algebraic, Number Theoretic, and Topological Aspects of Ring Theory_, Springer, 2023, 343–350.]
