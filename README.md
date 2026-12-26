# Erdős Problem #75: a matching upper bound for the triple Specker graph

**Partial result about one graph. It does not solve #75.**
**Author:** Txena (Independent)

## Result

The vertices of the triple Specker graph $S$ are the increasing triples of countable ordinals. Triples $x,y$ are adjacent if, in one of the two orders, $x_0<x_1<y_0<x_2<y_1<y_2$. Let $f_S(n)$ be the least independence number of an $n$-vertex subgraph. For every $n\ge2$,

$$\frac{n}{2\lceil\log_2(3n)\rceil-2}\ \le\ f_S(n)\ \le\ \frac{36n}{\lceil\log_2 n\rceil},$$

so $f_S(n)=\Theta(n/\log n)$. The contribution is the **upper bound**. It removes the $\log\log n$ factor from Theorem 2 of [Erdős, Hajnal and Szemerédi (1982)](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4). The lower bound was known, from [Avart, Łuczak and Rödl (2014), Lemma 3.8](https://doi.org/10.4064/fm226-2-6).

The upper bound comes from the triples $(a,\,a+2^i,\,a+2^{i+1})$ with $a<2^L$ and $i<L$. These $L2^L$ triples contain no independent set larger than $6\cdot2^L$.

![A largest independent set in the grid with L = 3](figures/independent_set_H3.png)

![Exact finite values against the proved bound](figures/grid_maxima.png)

## What is checked, and how

| Statement | Lean 4 kernel | Other evidence |
|---|---|---|
| Grid bound $6\cdot2^L$ for every $L$ | yes | proof in the draft |
| Both sides of the box for every $n\ge2$ | yes, over any strict linear order (upper bound: one containing an increasing sequence) | proof in the draft |
| Grid maxima 2, 7, 16, 37 for $L=1,\dots,4$ | yes | Python and C++ searches |
| Grid maximum 78 for $L=5$ | only that 78 is attained | Python and C++ searches |
| No proper colouring by natural numbers | yes, for any order in which every sequence is strictly bounded | proof in the draft |
| $\omega_1$ is such an order, and $S$ has $\aleph_1$ vertices | **no** | standard facts |

The Lean project uses no Mathlib, no `sorry`, no `native_decide` and no added axioms. Its theorems depend only on Lean's standard `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean` holds the definitions and statements, `Solution.lean` the proofs, and `Witnesses.lean` checks that the hypotheses can be met.

## Reproduction

```sh
lake build
python3 checks/witness.py               # about 4 s
python3 checks/witness.py --self-test   # planted errors must be rejected
python3 checks/audit_final.py
g++ -std=gnu++17 -O3 checks/crosscheck.cpp -o /tmp/erdos75-check
/tmp/erdos75-check 5                    # about 5 minutes
```

`figures/generate_figures.py` redraws the figures and needs matplotlib.

## Scope and limitations

- This concerns one graph. It gives no bound for other graphs of order and chromatic number $\aleph_1$.
- The first question in #75 ($n^{1-\epsilon}$) already had a positive answer from this same graph. The second (a linear bound) is not addressed. Cinna Davis [reports](https://itsdavis.com/solved-conjectures/results/erdos-hajnal-szemeredi-independence/) that it is independent of ZFC, which we have not verified.
- The upper bound is asymptotic. With the constant 36 it is weaker than $f_S(n)\le n$ until $n>2^{36}$, and the grid bound says nothing before $L=7$. The finite table does not demonstrate the improvement.
- The argument refines the 1982 method and is short. No earlier $O(n/\log n)$ bound was found in the sources checked on 26 December 2026, but the search was not exhaustive and priority is not claimed.
- The work was produced with AI systems. No human has independently checked it.

See `SUBMISSION_DRAFT.md` for proofs, attribution and AI disclosure.
