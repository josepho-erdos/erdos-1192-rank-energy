# Erdős #1192 · Low-rank digits in the square-mean basis problem

**Partial result.** We give a necessary condition on the digits of a putative basis and prove the optimal energy exponent for arbitrary subsets of a finite matrix model. With full finite coverage, the upper and lower bounds differ by a factor of order at most $(\log q)^2$. Existence of an infinite basis for every order remains open.

## Question

For $A\subseteq\mathbb N$, let $f_r(s)$ count the ordered $r$-tuples in $A^r$ of sum $s$, allowing repetitions. [Erdős problem 1192 as formalized by Google DeepMind](https://github.com/google-deepmind/formal-conjectures/blob/dd016380aeb0a3dec5dc4f1c20107c72288f50cf/FormalConjectures/ErdosProblems/1192.lean) asks whether, for every integer $r\ge2$, some $A$ has both $f_r(s)>0$ for all sufficiently large $s$ and

$$
\sum_{s\le x} f_r(s)^2=O(x).
$$

Ruzsa settled order two. The Erdős–Rényi density result achieves the energy bound without requiring coverage.

## What this note proves

Consider order three. Write the first $p^{18}$ nonnegative integers as strings of 18 base-$p$ digits for a prime $p$. Arrange the digits in a $6\times3$ matrix. For a basis with the requested energy, the prefix contains $\asymp_A p^6$ elements of $A$, but **at most $O_A(p^{17/3})$** of them can have matrix rank at most one. This holds even after any invertible affine change of the digits over $\mathbb F_p$.

More generally, fix $n=rk$, $m\ge n$, $k\ge1$. In $G=\mathbb F_q^{m\times n}$ write $Q=q^{mn}$ and let $D_k$ consist of matrices of rank at most $k$. Define

$$
\Delta=\max_{t\in\{0,\ldots,n-k\}} t(m-n-t).
$$

For a finite set $B$ write $E_r(B)$ for the number of ordered pairs of ordered $r$-tuples of equal sum. At size $|B|=Q^{1/r}$, the minimum energy over $h$-dimensional error subspaces $T$ and sets $B\subseteq D_k+T$ is

$$
\asymp Q(1+q^{\Delta-h}).
$$

The lower bound applies to every such $T$. The proof counts common kernels of the summands. It needs no parametrization or uniformity of the chosen points. Forcing $rB=G$ still allows energy $O(Q(1+q^{\Delta-h})(\log q)^2)$ at size $O(Q^{1/r}(\log q)^{1/r})$. The exact exponent without coverage does not remove this logarithmic gap.

## How to check

Run from the root with Python 3.9 or newer. Only the standard library is needed.

    python -I verify.py

The checker should end with

    OK   All finite checks passed. The asymptotic proofs are in WRITEUP.md.

Errors produce a nonzero exit code and a `FALLO / FAIL` message. The checker recomputes the finite data with exact integer operations. It tests six examples, both error-space collision identities over all 255 binary lines in dimension eight, and decomposition counts for two matrix spaces. It does not certify a theorem for all fields.

| File | Contents |
| --- | --- |
| [WRITEUP.md](WRITEUP.md) | Statements, proofs, attribution and scope |
| [note.pdf](note.pdf) · [note.typ](note.typ) | Seven-page article and editable Typst source |
| [certificates/cases.json](certificates/cases.json) | Integer encodings of the six sets and expected counts |
| [verify.py](verify.py) | Independent checker for the finite claims |
| [RESEARCH.md](RESEARCH.md) | Research log in Spanish, prior work, review and data conventions |

## Credit

[Cinna Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/54dcdeda32c65d6674a1e6f510b83ff1d1fd257c/results/erdos-1192-quadratic-energy/PROOF.md) previously studied a threshold for errors around quadratic images of critical input dimension. We consider arbitrary selections from a higher-dimensional rank variety. The covering argument uses [Janson's inequality](https://yufeizhao.com/pm/8.pdf). See [Section 8 of the write-up](WRITEUP.md#8-scope-sources-and-checks) for details.

**Josepho.** Mathematics, writing and code by ChatGPT (OpenAI, GPT-6 in Codex). A second instance of the same model reviewed the argument adversarially. This is a research draft for independent review.
