# Finite automorphism cycles

This Lean 4 project formalizes the following result: 

For a finite group $G$, the following
conditions are equivalent.

1. Some positive iterate of the full automorphism group is isomorphic to $G$.
2. $\textrm{Aut}(G) \cong G$.
3. $G$ belongs to exactly one family in the table.

In every row $K$ is finite and complete, meaning that conjugation
$K \to \textrm{Aut}(K)$ is bijective. Write $K_{\mathrm{ab}}$ for
its abelianization.

| Group | Condition on $K_{\mathrm{ab}}$ | Hypercenter |
|---|---|---|
| $K$ | None | $1$ |
| $C_2 \times K$ | The Sylow 2-subgroup is nontrivial and cyclic | $C_2$ |
| $D_4 \times K$ | Odd order | $D_4$ |

Here $D_4$ has order eight, written `DihedralGroup 4` in Mathlib.
Every decomposition gives $K \cong G/Z_\infty(G)$, and the least positive
return time is one whenever a positive return exists.

## Checking the proof

Install [elan](https://github.com/leanprover/elan) and run the following
from the project root. The toolchain and Mathlib are pinned to v4.37.1.
The cache command fetches the dependencies of the project imports.

```sh
lake exe cache get FiniteAutomorphismCycles/CocycleBasis.lean
lake build
lake env lean Audit.lean
```

For an independent comparison, start from a clean checkout on Linux with
Bubblewrap and unprivileged user namespaces available. The toolchain supplies
the Comparator command.

```sh
lake exe cache get FiniteAutomorphismCycles/CocycleBasis.lean
lake comparator
```

[Challenge.lean](Challenge.lean) imports only Mathlib and spells out the
iteration, completeness, family conditions and hypercenter. Its single
`sorry` marks the problem for Comparator. [Solution.lean](Solution.lean)
imports the proof and supplies `finite_automorphism_cycles` independently.
[comparator.json](comparator.json) allows only `propext`, `Classical.choice`
and `Quot.sound`. The [audit](Audit.lean) prints the dependencies of eight
theorems, including the final declaration.

The family tag is the proposed hypercenter order $1$, $2$ or $8$. No
assumption about the actual hypercenter enters the definition of a family.
Uniqueness applies to the tag. The theorem identifies the isomorphism type
of *every* witnessing complete factor.

## Reading the argument

The main proof is [FiniteAutomorphismCycles.classify](FiniteAutomorphismCycles.lean).
The following files give entry points into its dependencies.

1. [Iteration](FiniteAutomorphismCycles/Iteration.lean) builds successive full
   automorphism groups with `MulAut`. A positive return marks a finite cycle.
2. [Reduction](FiniteAutomorphismCycles/Reduction.lean) splits off the
   hypercenter. The resulting complete quotient is
   intrinsic. Character counts distinguish the coprime case from the case
   with a binary factor and an odd nilpotent remainder.
3. [PrimeCycle](FiniteAutomorphismCycles/PrimeCycle.lean) describes the
   prime-power cycles. The maximum order of an elementary abelian subgroup
   is a key invariant. Once a one-step inequality holds at every phase, a
   strict increase anywhere would contradict the return.
4. [OddCycles](FiniteAutomorphismCycles/OddCycles.lean) excludes nontrivial
   odd-primary cycles and reduces a nilpotent return to a 2-group. The
   argument projects onto the largest prime dividing a phase order.
5. [Singular](FiniteAutomorphismCycles/Singular.lean) completes the 2-group
   analysis. The nilpotent possibilities are the trivial group and $D_4$.
   An odd nilpotent remainder must therefore be trivial.
6. [Families](FiniteAutomorphismCycles/Families.lean) proves the converse
   and identifies the hypercenter and quotient for each decomposition.
   The different hypercenter orders give exclusivity.

All project-specific arguments are included here. Building requires only the pinned Lean
toolchain and the dependencies in [lake-manifest.json](lake-manifest.json).
