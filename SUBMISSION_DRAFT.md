# A matching upper bound for the triple Specker graph

verdict: ready_to_submit

**Erdős problem** [#75](https://www.erdosproblems.com/75)  
**Submission type** Partial result for a specific graph  
**Public name** Txena

## Summary

For the classical triple Specker graph, the minimum independence number of an induced subgraph on $n$ vertices is $\Theta(n/\log n)$. The contribution here is the **upper bound**. A family of equally spaced triples with gaps that are powers of two removes the $\log\log n$ factor from the bound in [Erdős, Hajnal and Szemerédi, Theorem 2, pp. 120–121](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4). The matching lower bound in order is known. It follows from [Avart, Łuczak and Rödl, Lemma 3.8, p. 180](https://www.impan.pl/shop/en/publication/transaction/download/product/88526?download.pdf=#page=8), whose recursive colouring is the one used below.

This graph has $\aleph_1$ vertices and chromatic number $\aleph_1$. It meets the $n^{1-\epsilon}$ requirement in #75 for every fixed $\epsilon>0$ and all sufficiently large $n$, since $\log n=o(n^\epsilon)$. Its worst-case independence fraction therefore decays on the scale $1/\log n$.

## Theorem

Let $S$ have as vertices the strictly increasing triples of countable ordinals. Two triples are adjacent if, in one of the two orders,
$$
x_0<x_1<y_0<x_2<y_1<y_2.
$$
Write $\alpha$ for independence number and put
$$
f_S(n)=\min_{A\subseteq V(S),\ |A|=n}\alpha(S[A]).
$$
Deleting edges cannot decrease $\alpha$, so allowing arbitrary subgraphs gives the same minimum. Every finite configuration can be relabelled by the ranks of its ground points. Thus the graph on natural-number triples has the same function $f_S$.

For every integer $n\ge2$,
$$
\boxed{\frac{n}{2\lceil\log_2(3n)\rceil-2}
\ \le\ f_S(n)\ \le\ \frac{36n}{\lceil\log_2 n\rceil}.}
$$
For the upper bound we use the induced graph $H_L$ on the following triples for each integer $L\ge1$, with $a,i$ nonnegative integers.
$$
T(a,i)=(a,a+2^i,a+2^{i+1}),\qquad a<2^L,\quad i<L.
$$
Then
$$
|V(H_L)|=L2^L,\qquad \alpha(H_L)\le6\cdot2^L.
$$

## Proof of the upper bound

The first coordinate and the first gap recover $a$ and $i$, so the stated vertex count holds. Write $N=2^L$. Fix an independent family $I$ in $H_L$. For each $a$ let
$$
D_a=\{i:T(a,i)\in I\}.
$$
Separate the triples into two classes.

1. If there is no $M\in D_a$ with $M\ge i+2$, charge $T(a,i)$ to its first point $a$. Any two scales charged there differ by at most one. This counts at most $2N$ triples.
2. Otherwise charge $T(a,i)$ to its last point $b=a+2^{i+1}$. Suppose two triples $T(a,i),T(a',i')$ charged to the same $b$ have $i'\ge i+2$. Choose $M\in D_a$ with $M\ge i+2$. Then
   $$
   a' < b-2^{i'} < a < b < a+2^M < a+2^{M+1}.
   $$
   Indeed $b-2^{i'}=a'+2^{i'}$ and $a=b-2^{i+1}$. The chain makes $T(a',i')$ adjacent to $T(a,M)$, both in $I$. This contradiction leaves at most two scales per $b$, and each scale determines the start. As $b\le(N-1)+N<2N$, the second class contains at most $4N$ triples.

Thus $|I|\le6N$. The higher scale $M$ only needs to belong to the original family. It can be in either class.

**Every size.** Choose $j\ge1$ with $j2^j\le n\le(j+1)2^{j+1}$. Such a $j$ exists since these consecutive sizes start at 2 and grow without bound. Keep any $n$ vertices of $H_{j+1}$. Put $k=\lceil\log_2 n\rceil$. Since $j+1\le2^j$, we have $n\le2^{2j+1}$ and $k\le2j+1\le3j$. Every independent set $I$ on the retained vertices satisfies
$$
k|I|\le 3j\cdot6\cdot2^{j+1}=36j2^j\le36n.
$$

## Lower bound and relation to #75

Here is a direct version of the known colouring argument. Replace the at most $3n$ ground points by their ranks starting at zero. Put $K=\lceil\log_2(3n)\rceil$. For each triple, take the smallest aligned interval $[m2^{i+1},(m+1)2^{i+1})$ containing it. The two endpoints are in opposite halves. The interval holds at least three points, so $1\le i<K$. Colour by $i$ and the half containing the middle point.

Adjacent triples with the same $i$ have overlapping intervals because $y_0<x_2<y_1$. Aligned intervals of equal length that overlap are identical. In this common interval, $y_0$ is in the left half and $x_2$ in the right. Thus $x_1<y_0$ puts $x_1$ on the left and $y_1>x_2$ puts $y_1$ on the right. The colours differ. A largest colour class among at most $2(K-1)$ classes proves the lower bound.

For completeness, $|V(S)|=\aleph_1$, and no countable colouring is proper. Fix a colouring by natural numbers. For each colour, call a complete triple good if it has that colour. Recursively call a shorter increasing prefix good for that colour if uncountably many next entries extend it to good prefixes. Every prefix is good for some colour by backward induction, since a countable union of countable sets is countable. Starting with a colour good at the empty prefix, extend two triples in the order $x,x,y,x,y,y$, always preserving goodness and exceeding all previous entries. Uncountable subsets of $\omega_1$ are unbounded, so this gives a monochromatic edge.

## Exact finite data

These are maxima for the specified $H_L$. They give upper bounds on $f_S(L2^L)$.

![A largest independent set in the grid with L = 3](figures/independent_set_H3.png)

![Exact finite values against the proved bound](figures/grid_maxima.png)

| $L$ | Vertices | Edges | $\alpha(H_L)$ |
|---:|---:|---:|---:|
| 1 | 2 | 0 | 2 |
| 2 | 8 | 1 | 7 |
| 3 | 24 | 17 | 16 |
| 4 | 64 | 143 | 37 |
| 5 | 160 | 881 | 78 |

The saved lists certify attainability. For $L\le4$ a saved cover of the grid by single vertices, edges and 5-cycles certifies optimality, since these parts meet an independent set in at most 1, 1 and 2 vertices. Lean checks both. For $L=5$ optimality rests on two separate searches. The Python search splits connected components and branches on keeping a vertex (deleting its closed neighbourhood) or dropping it. An isolated vertex can always be kept, and a leaf can replace its neighbour in a maximum independent set. The C++ search prunes using a cover by cliques.

## Prior work

- [Erdős, Hajnal and Szemerédi (1982), Problem 2 and Theorem 2](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4) ask the linear question and already exclude this graph with $f_S(n)=O(n\log\log n/\log n)$. Their proof also uses triples $\{t,t+a_{2i},t+a_{2i+1}\}$, with gaps growing by powers of $\log n$. The improvement here comes from dyadic gaps and counting by both first and last points, so it refines their method.
- [Avart, Łuczak and Rödl (2014)](https://doi.org/10.4064/fm226-2-6) give the logarithmic colouring bound for type $112122$. [Avart, Kay, Reiher and Rödl (2017)](https://arxiv.org/abs/1603.05134) determine the chromatic number of finite type graphs up to constants, which is $\Theta(\log r)$ for this type on $r$ points. A lower bound on chromatic number does not by itself bound $\alpha$ from above, so that theorem does not give the upper bound here. We claim nothing new about the chromatic number. [Chojecki's note](https://www.ulam.ai/research/erdos75.pdf) applies the Specker construction to the weaker question. [The archived April discussion](https://github.com/erichou1/erdos-open-problems/blob/4b4ec96f1c81492af02f814c65825a5106e0af60/forum_threads/75.json) also records Sothanaphan's observation of the $n/\log n$ lower bound and Bloom's reference to the 1982 paper.
- [Adam Henriksson's preprint of 9 December 2026](https://zenodo.org/records/25021901) proves the lower bound $n/(2(1+\lfloor\log_2 n\rfloor))$ for a graph containing $S$ on the same vertices, so it holds for $S$. Since $\lceil\log_2 3n\rceil\ge\lfloor\log_2 n\rfloor+2$, it is at least as strong as the lower bound in the box. It contains no upper bound for $S$.
- [Cinna Davis's project](https://itsdavis.com/solved-conjectures/results/erdos-hajnal-szemeredi-independence/) reports a relative independence result for the unrestricted linear question. Its [vector-colouring and multiplicity arguments](https://itsdavis.com/solved-conjectures/results/erdos-hajnal-szemeredi-independence/proof/) overlap a separate part of our investigation. We claim no contribution for those arguments. They imply that $f_S(n)$ is not bounded below by a linear function, and we found no rate for $S$ in them.
- The sources checked on 26 December 2026 did not yield an earlier $O(n/\log n)$ upper bound for this minimum. This is a comparison with the cited literature, without a claim of priority.

## Reproduction

Python 3.10 or later with the standard library, and Lean 4.37.1 with Lake (pinned in `lean-toolchain`). No Mathlib.

```sh
lake build
python3 checks/witness.py
python3 checks/witness.py --self-test
python3 checks/audit_final.py
g++ -std=gnu++17 -O3 checks/crosscheck.cpp -o /tmp/erdos75-check
/tmp/erdos75-check 5
```

`witness.py` recomputes all five maxima, checks the saved sets and covers, tests the charging rule and the all-sizes arithmetic on finite ranges, builds the Lean project in a temporary directory and reads its axiom report. The self-test must reject 17 planted errors. `audit_final.py` shares no code with it. The C++ search takes about five minutes and also checks 207,672 instances of the strict inequality chain for $3\le L\le10$. All mathematical checks use integers.

## Scope and limitations

- The upper bound concerns one explicit family inside one graph. It gives no universal upper bound for all graphs of order and chromatic number $\aleph_1$. We do not settle the linear existence question or verify the reported forcing arguments.
- The order of growth is sharp. The constants are unoptimized. The boxed upper bound is weaker than the trivial $f_S(n)\le n$ until $\lceil\log_2 n\rceil>36$, that is until $n>2^{36}$, so its content is asymptotic. For the grids themselves, the bound $6\cdot2^L$ already follows by counting vertices when $L\le6$ and is nontrivial from $L=7$. The finite table alone cannot establish the asymptotic improvement.
- **Checked by Lean** (`Challenge.lean` has the statements, `Solution.lean` the proofs): the size of $H_L$ and $\alpha(H_L)\le6\cdot2^L$ for every $L$; both sides of the box for every $n\ge2$ over any strict linear order, where the upper bound assumes the order contains an increasing sequence; $\alpha(H_L)=2,7,16,37$ for $L\le4$; an independent set of size 78 for $L=5$; and that no colouring by natural numbers is proper when every sequence in the order is strictly bounded.
- **Not checked by Lean**: that $\omega_1$ is such an order, that $|V(S)|=\aleph_1$, that $\aleph_1$ colours suffice (one per vertex), the optimality of 78 for $L=5$, and the comparison with #75 and the literature. Formulating the two bounds as the function $f_S$ is a reading of the Lean statements, which speak of lists of triples.

## AI tools used

Claude Opus 5.6 (rounds 1–5) developed the dyadic construction, the initial proofs and the finite searches. OpenAI Codex (GPT-6, round 6) compared the claims with primary sources, derived the all-sizes estimate, formalised the Specker arguments in Lean, checked the code and certificates, and revised this write-up. Separate Codex checks translated the Lean statements back to mathematics without seeing their proofs. A final Claude Opus 5.6 audit reran everything from a clean copy, read the 1982 source for the baseline bound, and added `audit_final.py`. A later review by Claude Opus 5.6 rechecked the literature, extended the Lean proofs to arbitrary linear orders, the lower bound and the uncountable chromatic number, and added the covers, the figures and `witness.py`. No human has independently checked this work.
