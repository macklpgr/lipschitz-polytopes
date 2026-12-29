# Faces of graph Lipschitz polytopes

[Hexagon 2612.10442](https://hexagonmath.org/2612.10442) · [interactive page](https://onlytheorems.com/paper/lipschitz-polytopes)

Take a connected graph with n vertices and choose one of them as the root. Look at all real functions on the vertices that are zero at the root and change by at most one along each edge. They form a centrally symmetric polytope of dimension n − 1. Kalai conjectured in 1989 that a centrally symmetric polytope of dimension d has at least 3ᵈ nonempty faces, counting the polytope itself. For these polytopes that means 3ⁿ⁻¹.

The conjecture is open, also for the polytopes of arbitrary graphs. This paper proves it for three classes of graphs:

1. **Many neighbours.** The sum of (2/3)^deg(v) over all vertices v is at most one. This holds if every vertex has at least log n / log 1.5 neighbours.
2. **One root.** For some vertex o, the vertices that are not o and not adjacent to o have no edges between them. More generally, in each connected component of the graph on these vertices, all vertices have the same neighbours outside the component.
3. **Two distinguished vertices.** A similar condition with two vertices in place of o.

By polarity the same bound holds for the symmetric edge polytopes of these graphs. A last section gives a sufficient condition for polytopes that come from totally unimodular matrices, in terms of the ranks of a matrix of signed circuits.

If some vertex is adjacent to all others, the bound was already known from work of Sanyal and Winter. If the graph has no even cycle, it follows from Stanley's theorem on simplicial polytopes.

- The paper: [PDF](paper/main.pdf), [source](paper/main.tex)
- The Lean proof of the first criterion: [Dense.lean](lean/Dense.lean)
- Tests: [graphs.py](check/graphs.py), [count.cpp](check/count.cpp), with their [output](check/output.txt)

## Check it yourself

**Programs.** They use exact arithmetic and need Python 3.8 or later and a C++ compiler. This runs both and compares the result with `check/output.txt`, in about a minute:

```sh
sh check/all.sh
```

- `graphs.py` takes all 142 connected graphs with two to six vertices, computes the true faces of each polytope, tests the hypotheses for every choice of the distinguished vertices, and runs the constructions of the proofs whenever they hold. It also tests the signed circuits, random edge lengths and some larger graphs.
- `count.cpp` counts the faces for all connected graphs with at most seven vertices in a different way, with separate code for the hypotheses. The bound holds for all of them.

These are tests on small cases and do not replace the proofs.

**Lean.** `lean/Dense.lean` proves the bound under the first criterion, and its version with the smallest degree, with Lean 4.37.1 and Mathlib. The formal statement is about nonempty convex extreme subsets. For a polytope these are its nonempty faces. That fact, and the dimension of the polytope, are not in the Lean proof. The other theorems have not been checked in Lean.

```sh
cd lean && lake exe cache get && lake build
```

This version was built from this folder on 28 December 2026, and `leanchecker` accepted the compiled proof. [audit-output.txt](lean/audit-output.txt) shows the formal statements and the axioms used: propext, Classical.choice and Quot.sound.

## Who did what

AI systems run by Mack Grenfell did the mathematics and the writing. GPT-6.3 Astra in Codex found the theorems and the proofs and wrote the first drafts and the Lean proof. Claude Opus 5.6 merged the drafts into this paper, checked the proofs again line by line, added missing steps, and wrote the tests.

No person has checked the proofs, and the paper has not been peer reviewed. The section on signed circuits uses [an earlier preprint](https://hexagonmath.org/2612.10275) made in the same way. If you find a mistake, please open an issue.

Code is under the MIT licence, and the paper is under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
