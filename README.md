# A counterexample to Schinzel’s fixed-divisor conjecture

**Marcos Pozzi · 10 December 2026** · [Research note (PDF)](paper/note.pdf) · [Editable Typst source](paper/note.typ)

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

OpenAI Codex (Sol) assisted in the search and formalization. Lean 4 checked the theorem. Independent specialist review and assessment of historical priority remain pending.

- A. Schinzel, [On fixed divisors of forms in many variables, I](https://doi.org/10.7146/math.scand.a-17104).
- D. Prasad, K. Rajkumar and A. S. Reddy, [A survey on fixed divisors](https://doi.org/10.5802/cml.54), Conjecture 4.3.
