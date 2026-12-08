# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Chu et al.’s Problem 1 on recurrences for Schreier multisets with arbitrary multiplicities

## Original statement

    Fix positive integers $p,q$. For each $n\ge 1$, choose an arbitrary row of nonnegative multiplicities $(s_{n,1},\ldots,s_{n,n})$. Let $a_n$ count the distinct submultisets $F$ of this row that contain $n$ and satisfy $q\min F\ge p|F|$.
    
    Does every such array yield a sequence determined eventually by a fixed function of finitely many preceding counts? Precisely, for each choice of $p,q$ and the entire array, do there exist an order $r\ge 0$, a starting index $N\ge r+1$, and a function $R\colon\mathbb Z_{\ge 0}^{\,r}\to\mathbb Z_{\ge 0}$ such that for every $n\ge N$,
    $$a_n=R(a_{n-1},\ldots,a_{n-r})?$$

## Source or original work

    Chu, Geng, King, Miller, Tresch and Vasseur. Linear Recurrences from Counting Schreier-Type Multisets. Integers 26 (2026), #A53. DOI 10.5281/zenodo.19949535. §1, Problem 1, printed and PDF p. 2. The same general question appeared as Problem 1.1 in arXiv:2509.05158v1 on 5 September 2025. The fixed-multiplicity special case with q = 1 is proved in journal Theorem 1, and §5 Problem 2 treats fixed (s,p,q).

## Definitions and assumptions

    The row at $n$ has $s_{n,i}$ indistinguishable copies of each $i\in\{1,\ldots,n\}$. The rows have no consistency requirement, and the diagonal entry $s_{n,n}$ may be any nonnegative integer. The size $|F|$ counts multiplicities, and requiring $n\in F$ makes the minimum well-defined. The input to $R$ is ordered from the most recent count to the oldest and is empty when $r=0$. The question takes a recurrence to mean a fixed function of these past counts, as in the paper’s constant-coefficient examples. It permits a different order, start and function for every array.
