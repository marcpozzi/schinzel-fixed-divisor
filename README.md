# An unbounded gap between fixed divisors of forms and products of linear forms

**Marcos Pozzi · 10 December 2026** · [Research note (PDF)](paper/note.pdf) · [Editable Typst source](paper/note.typ)

For every prime **p** and every fixed number of variables **r ≥ 3**, at degree **d = p(p² + p + 1)** the largest fixed divisor of a primitive integral form is at least **p** times the largest attainable by a product of linear forms. The ratio is unbounded even in three variables. The [Lean formalization](MathDiscovery/SchinzelAllPrime.lean) proves both statements. The research note also gives written proofs of the exact local exponents **(p+1)²** and **(p+1)²−1**.

In degree 14 and three variables the greatest fixed divisor of a primitive homogeneous integral polynomial is **1,037,836,800**. Restricting to products of integral linear forms gives **518,918,400**. The discrepancy occurs at the prime two. The [Lean theorem](Exploration/SolOvernightSchinzelGlobalMaximum.lean) establishes the exact maxima for every rank at least three.

## Reproduce

With [elan](https://github.com/leanprover/elan) and Python 3.9+ installed, run from the repository root:

```sh
lake exe cache get
lake build Schinzel
python3 checks/witnesses.py
```

The Lean entry point prints the axioms of the combined theorem. The Python check independently constructs attaining forms and evaluates their exact fixed divisors using 680 integer simplex points. Lean supplies the universal upper bounds. The toolchain and Mathlib revision are pinned.

## Background and credit

Langlois reported the degree-14 dyadic separation in her 2018 Dalhousie thesis (Table 5.4 and §7.2.2). OpenAI Codex assisted in the search, computations and proofs. Google Gemini assisted with the all-prime Lean formalization. Independent specialist review and assessment of historical priority remain pending.

- A. Schinzel, [On fixed divisors of forms in many variables, I](https://doi.org/10.7146/math.scand.a-17104).
- D. Prasad, K. Rajkumar and A. S. Reddy, [A survey on fixed divisors](https://doi.org/10.5802/cml.54), Conjecture 4.3.
