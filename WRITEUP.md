# Low-rank digit patterns in the square-mean basis problem

**Josepho · 30 December 2026 · Research draft for Erdős problem 1192**

## 1. The question and the result

For $A\subseteq\mathbb N$, count ordered tuples with repetitions by
$f_r(s)=\#\{(a_1,\ldots,a_r)\in A^r:\sum_i a_i=s\}$.
[Erdős #1192](https://github.com/google-deepmind/formal-conjectures/blob/dd016380aeb0a3dec5dc4f1c20107c72288f50cf/FormalConjectures/ErdosProblems/1192.lean)
asks whether for every $r\ge2$ there is an $A$ with $f_r(s)>0$ for all sufficiently large $s$ and $\sum_{s\le x} f_r(s)^2=O(x)$.

The result here is a **necessary condition on the digits of such a set**, together with bounds for the finite model that gives this condition. The general existence question remains open.

Fix integers $r\ge2$, $k\ge1$, $n=rk$, $m\ge n$. Let $q$ grow through prime powers. Put

$$
G=\mathbb F_q^{m\times n},\qquad Q=q^{mn},\qquad
N_0=Q^{1/r}=q^{mk},\qquad
\Delta=\max_{0\le t\le n-k}t(m-n-t).
$$

All maxima over dimensions are over integers. Constants in asymptotic comparisons may depend on $r,k,m$. Write $R_j$ for the matrices of rank exactly $j$ and $D_k$ for those of rank at most $k$. For a finite set $B$ in an abelian group, $E_r(B)$ counts ordered pairs of ordered $r$-tuples in $B$ with the same sum. Tuples may repeat entries. We also count labelled lists by their indices, even when two labels give the same value. Write $rB$ for the $r$-fold sumset.

**Theorem 1 (integer digits).** Let $p$ be prime, $q=p$, and let $\Phi$ send $[0,Q)\cap\mathbb Z$ to $G$ by reading the $mn$ base-$p$ digits, including leading zeroes, then applying any invertible affine map of the digit vector space. For any nonempty $T\subseteq G$ and any $A$ satisfying the square-mean bound,

$$
\#\{a\in A\cap[0,Q):\Phi(a)\in D_k+T\}
\ \ll_A\ N_0\min\left(1,\left(\frac{|rT|}{p^\Delta}\right)^{1/(2r)}\right).
$$

If $A$ is a basis as well, its prefix has size $\asymp_A N_0$. Thus $|rT|=o(p^\Delta)$ forces a vanishing fraction, uniformly in the affine map. For $r=3,k=1,m=6$ we get $\Delta=2$. At most $O_A(p^{17/3})$ of the first $p^{18}$ integers can belong to $A$ and have digit matrix of rank at most one, compared with $\asymp_A p^6$ elements of $A$ in that range.

**Theorem 2 (finite energy).** For any prime power $q$, nonempty $T\subseteq G$ and $B\subseteq D_k+T$ of size $N$,

$$
E_r(B)\ \gg\ N^r+\frac{N^{2r}}{Q}\left(1+\frac{q^\Delta}{|rT|}\right). \tag{1}
$$

For each $0\le h\le mn$ and all sufficiently large $q$, there is an $h$-dimensional linear subspace $T$ for which the reverse inequality up to a constant is attainable for every $1\le N\le |R_k|$, with a possibly different $B$ for each $N$. Here $|rT|=q^h$. At size $N_0$ the least possible energy over all such subspaces and sets is therefore $\asymp Q(1+q^{\Delta-h})$. The least dimension allowing $O(Q)$ energy at this size is $\Delta$.

**Theorem 3 (finite coverage).** For each $0\le h\le mn$ and all sufficiently large $q$, the same $T$ as in Theorem 2 can be chosen to admit a possibly different $B\subseteq D_k+T$ satisfying

$$
rB=G,\qquad |B|\ll N_0(\log q)^{1/r},\qquad
E_r(B)\ll Q(1+q^{\Delta-h})(\log q)^2. \tag{2}
$$

Every cover has $|B|\ge N_0$, so (1) and (2) determine the energy cost up to a factor $(\log q)^2$. We do not obtain a bounded second moment with coverage. For $m=2n$ one has $\Delta=\lfloor n^2/4\rfloor$ since $n-k\ge n/2$. For $m=n$ or $n+1$ the exponent is zero.

## 2. Kernel counts and the lower bound

Write $g(a,t)$ for the number of $t$-dimensional subspaces of $\mathbb F_q^a$, taken as zero if $t>a$. Counting ordered bases gives

$$
g(a,t)=\prod_{i=0}^{t-1}\frac{q^a-q^i}{q^t-q^i}
\asymp q^{t(a-t)}\quad (0\le t\le a).
$$

There are $\asymp q^{j(m+n-j)}$ matrices of rank $j$. Choose the $j$-dimensional row space and then an $m$-tuple of rows spanning it. In particular a uniform matrix has nullity $a$ with probability $\asymp q^{-a(m-n+a)}$.

Let $X$ have **any** distribution on $D_k$ and let $S$ be the sum of $r$ independent copies. For $0\le t\le n-k$, write $H_t(Y)=g(\dim\ker Y,t)$. If a $t$-space $W$ lies in every summand's kernel, it lies in the sum's kernel. With $b_W=\Pr(W\subseteq\ker X)$, convexity gives

$$
\mathbb E H_t(S)\ \ge\ \sum_W b_W^r
\ \ge\ g(n,t)^{1-r}g(n-k,t)^r
\ \gg\ q^{t(n-t)-rkt}.
$$

Indeed $\sum_W b_W=\mathbb E H_t(X)\ge g(n-k,t)$. For uniform $Y\in G$,

$$
\mathbb E H_t(Y)^2
\asymp\sum_{a=t}^n q^{-a(m-n+a)+2t(a-t)}
\asymp q^{-t(m-n+t)}.
$$

The exponent at $a$ is smaller than the exponent at $t$ by $(a-t)(m-n+a-t)$. With $S'$ independent and distributed as $S$, Cauchy–Schwarz on $\sum_y\Pr(S=y)H_t(y)$ now yields

$$
Q\Pr(S=S')\ \ge\ \frac{(\mathbb E H_t(S))^2}{\mathbb E H_t(Y)^2}
\ \gg\ q^{t(m+n-2rk-t)}=q^{t(m-n-t)}. \tag{3}
$$

Choose a maximizing $t$. For each $b\in B$ fix one expression $b=x_b+e_b$ with $x_b\in D_k$, $e_b\in T$. Apply (3) to $x_b$ for a uniform label $b$. Inside each fixed sum of the $x_b$'s, the error sums have at most $|rT|$ possible values. Splitting the tuple count into these classes loses at most this factor in the sum of squares. Merging coincident final sums can only increase that sum. This gives the last term of (1). Identical tuples give $N^r$, and Cauchy–Schwarz over $G$ gives $N^{2r}/Q$. Their maximum controls their sum up to a factor three.

## 3. Passing to the integers

Let $C$ be the subset of $A\cap[0,Q)$ counted in Theorem 1, and $B=\Phi(C)$. Equality of two $r$-term sums of images is equivalent to coordinatewise equality modulo $p$ of the two sums of digit vectors. The affine translation contributes the same vector on both sides. A coordinate sum lies between $0$ and $r(p-1)$, so each residue has at most $r$ lifts. For each fixed sum in $G$ there are therefore at most $r^{mn}$ possible integer sums, whatever carries occur. By Cauchy–Schwarz within the fibers,

$$
E_r(B)\le r^{mn}E_r(C)\le r^{mn}\sum_{s\le r(Q-1)}f_r(s)^2\ll_A Q.
$$

Here $E_r(C)$ counts integer equalities. Applying (1) proves the stated estimate. The same energy argument on the full prefix, or Cauchy–Schwarz over the possible integer sums, gives $|A\cap[0,Q)|\ll_A N_0$. If all large integers are represented, the prefix supplies at least $Q-O_A(1)$ tuples, proving the matching lower bound on its size.

There is also a finite sharpness statement for this transfer. With $T=\{0\}$ take $N=\lfloor p^{mk-\Delta/(2r)}\rfloor$ in Theorem 2. The resulting set pulls back to $N$ integers in $[0,Q)$ with energy $O(Q)$. To see the reverse comparison, each *integer* sum admits at most $r^{mn}$ sums of digit vectors modulo $p$. Starting with the units digit and zero incoming carry, the outgoing carry at each position is in $\{0,\ldots,r-1\}$. If $s_i$ is the digit of the integer sum and $c_i$ is the incoming carry, the digit total before carrying is $s_i+p c_{i+1}-c_i$. Thus the integer sum and all the carries determine every digit total. Thus $E_r(C)\le r^{mn}E_r(B)$. This sharpness concerns one finite interval and the energy condition alone.

## 4. A distribution with small energy

For a random variable $Z$ in $G$, let $P_s(Z)$ denote the probability that two independent sums of $s$ independent copies agree. Fix a nontrivial additive character $\psi$ of $\mathbb F_q$ and set $\widehat\mu_Z(F)=\mathbb E\psi(\sum_{a,b} F_{ab}Z_{ab})$. Orthogonality gives

$$
P_s(Z)=Q^{-1}\sum_{F\in G}|\widehat\mu_Z(F)|^{2s}.
$$

Indeed the average of the character over $F$ is one when the difference matrix vanishes and zero otherwise.

For $1\le j\le k$ put $\Delta_j=\max_{0\le t\le n-j}t(m+n-2rj-t)$, so $\Delta_k=\Delta$. If $X_j$ is uniform on $R_j$, then

$$
P_r(X_j)\ll q^{\Delta_j}/Q. \tag{4}
$$

To prove this, take a uniform $m\times j$ matrix $U$ and independently a uniform full-row-rank $j\times n$ matrix $V$. At frequency $F$ of rank $t$, averaging first over $U$ gives

$$
\widehat\mu_{UV}(F)=\Pr(FV^{\mathsf T}=0)=\frac{g(n-t,j)}{g(n,j)}.
$$

The row space of $V$ is uniform. The ratio vanishes for $t>n-j$ and is $O(q^{-jt})$ otherwise. Counting rank-$t$ frequencies bounds $QP_r(UV)$ by a constant times $\sum_{t=0}^{n-j}q^{t(m+n-t-2rj)}$. Each $U$ has full column rank with probability bounded below, and conditional on that event $UV$ is uniform on $R_j$ by change of bases. Conditioning **all** $2r$ left factors in the collision event costs a bounded factor. This proves (4).

Now take a uniform $h$-subspace $T$ of $G$. For fixed $T$, let $Z_T=X_k+e$ with $e$ uniform on $T$ and independent. For $s=1,r$, the difference of the two error sums is uniform on $T$. A fixed nonzero vector belongs to random $T$ with probability $(q^h-1)/(Q-1)$. Consequently

$$
\mathbb E_T P_s(Z_T)=q^{-h}\left(P_s(X_k)+
\frac{q^h-1}{Q-1}(1-P_s(X_k))\right).
$$

By (4), $P_1(X_k)=1/|R_k|$ and Markov's inequality, one can fix a single $T$ with

$$
P_r(Z_T)\ll (1+q^{\Delta-h})/Q,\qquad
P_1(Z_T)\ll q^{-h}/|R_k|+1/Q. \tag{5}
$$

When $h>0$ we also require that $T$ contain a matrix of rank at least $k$. A uniform nonzero vector of a uniform such subspace is uniform among all nonzero matrices. The probability of rank less than $k$ tends to zero by the rank count. Thus the extra condition holds with probability tending to one. For example, take four times each mean as the two Markov cutoffs. When $h=0$ use $T=\{0\}$.

## 5. Sampling without losing the exponent

The following observation applies to a distribution $Z$ obtained by mapping a uniform finite population of labels into $G$. Different labels can have the same image. Consider any of the following sampling rules with $L\ge1$.

- Take $L$ independent samples from $Z$.
- Take a uniform subset of $L$ labels without replacement.
- Keep labels independently with a common probability giving expected size $L$.

In each case the expected energy of the resulting **list**, counted by sample indices or retained labels, is

$$
\ll_r L^r+L^{2r}P_r(Z). \tag{6}
$$

Partition the $2r$ positions of an equality by equal indices or equal labels. Each block has coefficient equal to its number of positions on the left minus its number on the right, reduced in the field. Suppose $a$ coefficients are nonzero and $b$ vanish. Every vanishing block has at least two positions, so $a+2b\le2r$ even in small characteristic.

For independent samples there are at most $L^{a+b}$ assignments of distinct indices. For either subset rule, among $M$ labels the probability of retaining $u=a+b$ specified distinct labels is at most $(L/M)^u$. In the fixed-size case this follows by multiplying the successive conditional inclusion probabilities, with probability zero if $u>L$. After this bound, dropping distinctness when counting satisfying assignments gives at most $L^u$ times the probability of the equation on independent copies of $Z$.

For $a>0$, character orthogonality and Hölder on the uniform frequency space bound this probability by $P_r(Z)^{a/(2r)}$. Each nonzero coefficient permutes the frequencies, and the remaining Hölder factors can be filled with ones. When $a=0$ use probability one. Each partition thus contributes at most

$$
L^{a+b} P_r(Z)^{a/(2r)}
\le L^r\big(L^r P_r(Z)\big)^{a/(2r)}
\le L^r+L^{2r}P_r(Z).
$$

There are only boundedly many partitions. This proves (6).

For $h=0$ take $N$ labels without replacement from $R_k$. Equations (4) and (6) give the required upper bound. For $h\ge1$, use the fixed $T$ in (5) and $2N$ independent samples of $Z_T$. The expected number of equal pairs of sample values is at most $2N^2P_1(Z_T)=o(N)$ uniformly for $1\le N\le|R_k|$, since

$$
N P_1(Z_T)\ll q^{-h}+|R_k|/Q
\ll q^{-1}+q^{-(m-k)(n-k)}.
$$

With probability tending to one there are at least $N$ distinct values. By Markov's inequality we can at the same time keep the energy within a constant factor of (6). Discarding repetitions and surplus values only decreases energy. This completes the proof of Theorem 2. In particular $N_0\le|R_k|$ for large $q$, since $|R_k|/N_0\asymp q^{k(n-k)}$.

## 6. Many decompositions of a target

We next count the representations used to force coverage. Throughout, "edge" means an unordered set of $r$ distinct labels.

**Targets of rank at least $k$.** Let $Y\in G$ have rank $d\ge k$. Take an ordered direct sum of the row vector space $\mathbb F_q^n=W_1\oplus\cdots\oplus W_r$ with $\dim W_i=k$. Project each row of $Y$ onto the respective summands to get $Y=X_1+\cdots+X_r$. Keep only decompositions where every $X_i$ has rank $k$.

There are $|\mathrm{GL}_n(q)|/|\mathrm{GL}_k(q)|^r\asymp q^{n(n-k)}$ ordered decompositions before this restriction. For any one index the sum of the other $r-1$ spaces is a uniform $(n-k)$-space. Its annihilator is a uniform $k$-space in the dual. A projection fails to have rank $k$ only if this annihilator meets the annihilator of the row space of $Y$ nontrivially. The expected number of nonzero vectors in the intersection is

$$
\frac{(q^k-1)(q^{n-d}-1)}{q^n-1}.
$$

A nontrivial intersection contributes at least $q-1$ nonzero vectors. Its probability is at most this expectation divided by $q-1$, hence $O(q^{k-d-1})$. A union bound over $r$ projections leaves a fraction tending to one. Each retained $W_i$ is recovered as the row space of $X_i$, so all $X_i$ are distinct. Forgetting the order divides the count by $r!$. We have $\asymp q^{n(n-k)}$ edges uniformly in $Y$.

Fix $\ell$ terms, $1\le\ell<r$. If completion is possible their row spaces span a space of dimension $\ell k$. The sum $Y'$ of the remaining terms is prescribed. Its rank $s$ is at least $k$, since a suitable projection of its row space has dimension $k$. Write $b=(r-\ell)k$. The space spanned by the remaining row spaces must contain the $s$-space of rows of $Y'$. There are at most $g(n-s,b-s)\ll q^{(b-s)\ell k}$ choices for that $b$-space. Splitting it into the remaining $k$-spaces costs $O(q^{b(b-k)})$ choices. For a fixed splitting the projections are determined. The total number of completions is therefore

$$
\ll q^{(r-\ell)k(n-k)-\ell ks}
\le q^{(r-\ell)k(n-k)-\ell k^2}. \tag{7}
$$

**Targets of rank $1\le j<k$.** For such a $Y$, work in the space of matrices with columns in its column space, identified with $\mathbb F_q^{j\times n}$. Choose $r-1$ matrices freely and set the last to make the sum $Y$. Each is marginally uniform, so all have rank $j$ with probability tending to one. Pairs among the first $r-1$ coincide with probability $q^{-jn}$ each. The same holds for a pair involving the last by conditioning on all but one other free matrix when $r\ge3$. When $r=2$, repetition requires $2X_1=Y$, with at most one solution since $Y\ne0$, including in characteristic two. Thus there are $\asymp q^{jn(r-1)}$ edges, and $\ell$ prescribed terms allow at most $O(q^{jn(r-\ell-1)})$ completions.

## 7. Sampling a cover

Here is the form of [Janson's inequality](https://yufeizhao.com/pm/8.pdf) we use (Zhao, Theorem 8.1.2). Retain vertices independently, and let $\mu$ be the expected number of contained edges. Let $J$ be the sum over ordered pairs of distinct overlapping edges of the probability of retaining both. The probability of containing no edge is at most $\exp(-\mu+J/2)$.

Suppose for a target we have $\asymp q^{rD}$ edges, and any $\ell$ vertices together lie in at most $O(q^{(r-\ell)D-\ell c})$ edges for $1\le\ell<r$, with $D,c>0$ fixed. Take

$$
\rho=C(\log q)^{1/r}q^{-D}
$$

as retention probability. Then $\mu\asymp C^r\log q$. Classifying pairs by their exact overlap $\ell$ gives

$$
J\ll \sum_{\ell=1}^{r-1} q^{rD}\binom r\ell
q^{(r-\ell)D-\ell c}\rho^{2r-\ell}
\ll_C \sum_{\ell=1}^{r-1}(\log q)^{2-\ell/r} q^{-\ell c}=o(1).
$$

All constants are uniform in the target. For sufficiently large fixed $C$, the probability of missing a target is below $q^{-mn-1}$ for large $q$. A union bound gives simultaneous coverage with probability tending to one.

### 7.1. With an error space of positive dimension

Take $T$ as in (5) with $h\ge1$. The vertices are labels $(X,e)\in R_k\times T$, mapped to $X+e$. For a target $M$, at least $(1-k/q)q^h$ choices of $v\in T$ make $M+v$ have rank at least $k$. Indeed take $Y_0\in T$ with a nonvanishing $k$-minor. Along each line parallel to $Y_0$ the corresponding minor is a polynomial of degree $k$ with nonzero leading coefficient.

Apply the first decomposition in Section 6 to $M+v$ and choose $e_1,\ldots,e_r\in T$ of sum $-v$. This gives $q^{h(r-1)}$ label assignments to each edge. The label set recovers $v=\sum_i X_i-M$, and its images sum to $M$. The edge count is $\asymp q^{rD}$ with $D=k(n-k)+h$. Fixing $\ell$ labels leaves at most $q^h$ choices for $v$ and $q^{h(r-\ell-1)}$ error assignments per completion of the matrices. By (7) the required overlap bound holds with $c=k^2$.

The expected number of selected labels is $\asymp N_0(\log q)^{1/r}$. By (5) and (6) their expected energy is $O(Q(1+q^{\Delta-h})(\log q)^2)$. Markov's inequality for both quantities and the coverage conclusion give one sample meeting all requirements. Taking the image set preserves coverage and can only reduce size and energy.

### 7.2. With no error space

Use $T=\{0\}$. Include zero, and sample independently in each $R_j$, $1\le j\le k$, with $D=j(n-k)$ in the formula for $\rho$. For targets of rank at least $k$ use $R_k$ and (7). For targets of rank $1\le j<k$ use $R_j$ and the second decomposition in Section 6. Here $jn(r-1)=rD$ and $jn(r-\ell-1)=(r-\ell)D-\ell jk$, so $c=jk$ works. Zero is represented with repetitions.

The expected number in layer $j$ is

$$
L_j\asymp q^{j(m+k-j)}(\log q)^{1/r}
=N_0 q^{-(k-j)(m-j)}(\log q)^{1/r}.
$$

By (4) and (6) the expected energy in each layer is $O(Q q^\Delta(\log q)^2)$. For the exponent comparison needed here, write $u=\min(t,n-k)$ for $0\le t\le n-j$. Then $t-u\le k-j$ and

$$
t(m-n-t)-u(m-n-u)\le(k-j)(m-n),
\qquad m-j-t\ge m-n.
$$

It follows that $t(m+n-2rj-t)-2r(k-j)(m-j)\le \Delta$. Maximizing gives $\Delta_j-2r(k-j)(m-j)\le\Delta$ as required.

There are at most $k+1$ layers including zero. The $2r$-th root of energy is the $L^{2r}$ norm, with uniform measure on frequencies, of the unnormalized character sum over the set. Thus the triangle inequality controls the union by the sum of these roots. Taking simultaneous constant-factor bounds by Markov's inequality as before proves Theorem 3.

## 8. Scope, sources and checks

- The [Formal Conjectures file](https://github.com/google-deepmind/formal-conjectures/blob/dd016380aeb0a3dec5dc4f1c20107c72288f50cf/FormalConjectures/ErdosProblems/1192.lean) gives the ordered convention, Ruzsa's affirmative answer at order two (*A just basis*, 1990), and the Erdős–Rényi density result without coverage. See also the [working report on #1192](https://erdosproblemaday.com/report/1192) for the prefix-energy formulation.
- [Cinna Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/54dcdeda32c65d6674a1e6f510b83ff1d1fd257c/results/erdos-1192-quadratic-energy/PROOF.md) study the error dimension needed for images of quadratic maps with **critical input dimension**. Their work motivated the error-set formulation. Here the containing variety has dimension $k(m+n-k)>mk$. The selection of its points is arbitrary. In particular factoring a matrix as $UV$ uses more parameters than the critical dimension. We impose no critical-dimensional polynomial parametrization. The two thresholds concern different families.
- For context on carries in bounded dimension, see the earlier [coordinate-group transfer notes by Davis and OpenAI Codex](https://github.com/1337isnot1337/solved-conjectures/blob/934fb38cef0a3cab0c2a052336ddeb40d317d3ed/research/erdos-1192-square-mean-bases/VECTOR-TRANSFERS.md). Section 3 gives both comparisons used here directly.
- The [Janson inequality in Zhao's notes](https://yufeizhao.com/pm/8.pdf) is the external probabilistic estimate in Section 7. Sections 2–5 are independent of the covering argument. Subspace counts, character orthogonality and the probabilistic method are standard tools.
- The proposed contribution is the exponent for arbitrary subsets near the rank variety, its integer consequence, the matching finite energy construction and the covering estimate. No priority claim is made for elementary counting identities. The [research log](RESEARCH.md) describes the checks and limits of the search.
- The [checker](verify.py) reproduces finite tests from [the certificate](certificates/cases.json). The proof for growing fields is mathematical. The tests cover selected examples only.

**Attribution.** Josepho. Mathematical development, drafting and code by ChatGPT (OpenAI, GPT-6 in Codex). A second instance of the same model performed adversarial review. This is an AI-assisted research draft. No human peer review or formal verification of these results is claimed.
