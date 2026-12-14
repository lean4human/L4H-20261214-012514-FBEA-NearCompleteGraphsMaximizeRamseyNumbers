# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do near-complete graphs maximize the Ramsey number for a fixed edge count?

## Original statement

    Let $G$ be a finite simple graph with $m$ edges and no isolated vertices. Write $m=\binom{n}{2}+t$ with $0\le t<n$. Form $H$ from the complete graph $K_n$ by adding a new vertex adjacent to exactly $t$ vertices of $K_n$. Is
    $$R(G)\le R(H)$$
    for every such $G$ and every such edge count?

## Source or original work

    Erdős and Graham’s conjecture as stated in the UC San Diego Erdős graph problem collection, Ramsey Theory problem 10, and specified in Thomas F. Bloom’s Erdős Problem 545.

## Definitions and assumptions

    For a finite simple graph $X$, $R(X)$ is the least positive integer $N$ such that every red-blue edge coloring of $K_N$ contains a monochromatic copy of $X$. A copy uses distinct vertices and preserves edges. Extra edges among those vertices are allowed. If $t=0$, the newly added vertex of $H$ is isolated. The edge count ranges over all representations satisfying $0\le t<n$.
