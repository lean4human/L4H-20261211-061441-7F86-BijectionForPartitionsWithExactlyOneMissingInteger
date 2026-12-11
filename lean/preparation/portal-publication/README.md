# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A bijection for partitions with exactly one missing integer

## Original statement

    For a nonnegative integer $n$, let $\mathcal P(n)$ be the set of ordinary partitions of $n$. For $\lambda\in\mathcal P(n)$, write $L(\lambda)$ for its largest part and $m_r(\lambda)$ for the multiplicity of the part size $r$. Set $L(\varnothing)=0$. A missing integer is a positive integer $r<L(\lambda)$ with $m_r(\lambda)=0$.
    
    Let $A_n$ consist of the partitions in $\mathcal P(n)$ with exactly one missing integer. Let $B_n$ consist of those with exactly one part size of multiplicity two and every other occurring part size of multiplicity one. The authors ask for a bijective proof of the counting identity for these two families.
    
    For every $n\ge 0$, prove that Ferrers diagram transposition gives a bijection $A_n\to B_n$, with inverse also given by transposition. Here transposition sends $\lambda$ to its conjugate $\lambda^{\mathsf T}$, whose $i$-th part is the number of parts of $\lambda$ that are at least $i$, for $1\le i\le L(\lambda)$.

## Source or original work

    Subhash Chand Bhoria, Pramod Eyyunni, and Subhrangsu Santra. On the number of missing integers in partitions. arXiv preprint 2604.12557, version one, 2026. Opening paragraph of the concluding remarks on page sixteen, referring to Corollary Two dot Four on page three.

## Definitions and assumptions

    The parameter $n$ ranges over all nonnegative integers. Parts are positive, and repeated parts count with multiplicity. The unique missing size is strictly below the largest part. At $n=0$ both families are empty.
