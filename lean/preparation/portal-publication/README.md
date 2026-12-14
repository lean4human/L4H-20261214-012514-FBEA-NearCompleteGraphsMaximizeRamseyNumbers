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

## Source attribution

Authors: Paul Erdős, Ronald L. Graham

Location: UC San Diego Erdős graph problem collection, Ramsey Theory problem 10, Conjecture, near-complete construction in the More generally paragraph. The precise range is the main statement of Erdős Problem 545.

Adenwalla and StijnC documented the two-edge counterexample. LouisD documented further matching counterexamples. Cockayne and Lorimer determined the matching Ramsey numbers. Sudakov proved the exponential upper bound in the square root of the edge count.

Previous manuscript commit: `a3b529b7a90ec4bd51bde20142ff7ec1db039197`

## 中文题名

给定边数时，近完全图的 Ramsey 数最大吗？

## 中文题面

设 $G$ 是有 $m$ 条边且没有孤立顶点的有限简单图。将 $m$ 写成 $m=\binom{n}{2}+t$，其中 $0\le t<n$。在完全图 $K_n$ 中加入一个新顶点，使它恰与 $K_n$ 内的 $t$ 个顶点相邻，所得图记为 $H$。对每个这样的边数和图 $G$，以下不等式是否成立？
$$R(G)\le R(H)$$

## 中文假设

对有限简单图 $X$，$R(X)$ 是最小的正整数 $N$，使得 $K_N$ 的每种红蓝边染色都含有 $X$ 的单色副本。副本用不同顶点表示原图的不同顶点，并保留原图的边。所选顶点之间可以有额外的边。当 $t=0$ 时，$H$ 的新顶点是孤立顶点。边数遍历满足 $0\le t<n$ 的所有表示。

## 中文来源说明

加州大学圣迭戈分校 Erdős 图论问题集 Ramsey 理论第 10 题所载的埃尔德什与格雷厄姆猜想，以及托马斯·布卢姆编订的 Erdős 第 545 题。
