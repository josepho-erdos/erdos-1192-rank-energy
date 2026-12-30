#set document(title: "Low-rank digits in the square-mean basis problem", author: "Josepho", keywords: ("Erdős 1192", "additive bases", "higher energy"))
#let ink = rgb("#172c40")
#let teal = rgb("#056760")
#let muted = rgb("#476075")
#let hair = rgb("#b9c9cc")
#let ui(body, size: 9pt, fill: muted, weight: "regular") = text(font: "Segoe UI", size: size, fill: fill, weight: weight, body)
#let tag(body) = ui(body, size: 8.7pt, fill: teal, weight: "bold")
#let ref(url, body) = link(url, text(fill: teal, body))
#let thinrule() = line(length: 100%, stroke: (paint: hair, thickness: 0.55pt))
#let fc = "https://github.com/google-deepmind/formal-conjectures/blob/dd016380aeb0a3dec5dc4f1c20107c72288f50cf/FormalConjectures/ErdosProblems/1192.lean"
#let cd = "https://github.com/1337isnot1337/solved-conjectures/blob/54dcdeda32c65d6674a1e6f510b83ff1d1fd257c/results/erdos-1192-quadratic-energy/PROOF.md"
#let js = "https://yufeizhao.com/pm/8.pdf"
#let ep = "https://erdosproblemaday.com/report/1192"
#set page(paper: "a4", margin: (x: 21mm, top: 24mm, bottom: 23mm),
  header: context [
    #tag[ERDŐS PROBLEM 1192] #h(1fr) #ui[Additive combinatorics   /   Representation counts]
    #v(-4pt)
    #thinrule()
  ],
  footer: context [
    #thinrule()
    #v(-3pt)
    #ui[Josepho    ·    Research draft    ·    30 December 2026] #h(1fr) #ui[Page #counter(page).display("1") of #counter(page).final().first()]
  ],
)
#set text(font: "Libertinus Serif", size: 12.1pt, fill: ink, lang: "en")
#set par(justify: true, leading: .70em, spacing: 1.04em)
#set math.equation(numbering: none)
#show math.equation.where(block: true): set block(above: .88em, below: .88em)
#show heading.where(level: 1): it => block(above: 13pt, below: 9pt, ui(it.body, size: 17pt, fill: ink, weight: "bold"))
#show heading.where(level: 2): it => block(above: 13pt, below: 6.5pt, ui(it.body, size: 11.6pt, fill: teal, weight: "bold"))
#let claim(name, body) = block(inset: (x: 12pt, y: 9pt), fill: rgb("#edf6f4"), stroke: (left: 2pt + teal), width: 100%)[
  #tag[#name] #v(3pt) #body
]
#let title(body) = block(above: 0pt, below: 12pt)[
  #set par(leading: 5pt, justify: false)
  #text(font: "Libertinus Serif", weight: "bold", size: 26pt, fill: ink, body)
]
#let pr = math.op("Pr")
#let ex = math.op("E")
#let gl = math.op("GL")
#let number = sym.hash

#title[Low-rank digits in the square-mean \ basis problem]
#ui[Josepho   /   Mathematics, text and code by ChatGPT (OpenAI)]
#v(4pt)
For $A subset.eq NN$, let $f_r (s)$ count the ordered $r$-tuples in $A^r$ summing to $s$, with repetitions allowed. #ref(fc)[Erdős asked] whether for every $r >= 2$ some $A$ has $f_r (s)>0$ for all large $s$ and $sum_(s<=x) f_r (s)^2 = O(x)$. We give a necessary condition on its digits. The existence question remains open in general.

== The finite model
Fix integers $r>=2$, $k>=1$, $n=r k$ and $m>=n$. For a prime power $q$ put
$ G=bb(F)_q^(m times n), quad Q=q^(m n), quad N_0 = Q^(1/r)=q^(m k), quad
Delta = max_(0<=t<=n-k) t(m-n-t). $
The maximum is over integers. Write $R_j$ for matrices of rank $j$, $D_k$ for those of rank at most $k$, and $r B$ for the $r$-fold sumset. The energy $E_r (B)$ counts pairs of ordered $r$-tuples of equal sum. Constants may depend on $r,k,m$.

#claim[THEOREM 1   /   INTEGER DIGITS][
Take $q=p$ prime. Read all $m n$ base-$p$ digits of each integer in $[0,Q)$ as a matrix, including leading zeroes, and apply any invertible affine map of $G$. Denote the result by $Phi$. For every nonempty $T subset.eq G$ the square-mean bound forces
$ #number { a in A inter [0,Q) : Phi(a) in D_k+T } <<_A N_0 min (1, (frac(abs(r T),p^Delta))^(1/(2r))). $
A basis has $asymp_A N_0$ elements in this prefix under the same bound. Thus $abs(r T)=o(p^Delta)$ permits only a vanishing fraction in this pattern.
]

== Theorem 2   /   Finite energy
For any nonempty $T subset.eq G$ and $B subset.eq D_k + T$ of size $N$ we have
$ E_r (B) >> N^r + frac(N^(2r),Q) (1+ frac(q^Delta,abs(r T))). $ <lb>
For each $0<=h<=m n$ and all large $q$, some $h$-dimensional subspace $T$ admits a matching upper bound up to a constant for every $1<=N<=abs(R_k)$, using a possibly different $B$ at each size. At $N=N_0$ the optimal order is $Q(1+q^(Delta-h))$.

== Theorem 3   /   Finite coverage
The same $T$ can be chosen to admit a possibly different set $B subset.eq D_k+T$ with
$ r B = G, quad abs(B) << N_0 (log q)^(1/r), quad E_r (B) << Q(1+q^(Delta-h))(log q)^2. $
Every cover has $abs(B)>=N_0$. This leaves a factor $(log q)^2$ in energy.

#thinrule()
#ui[For order three, the restriction already applies to rank-one arrays of 18 digits arranged in six rows and three columns. Section 6 gives the resulting power saving.]

#pagebreak()
= 1   Common kernels force repeated sums
Let $g(a,t)$ count $t$-dimensional subspaces of $bb(F)_q^a$, with value zero if $t>a$. Counting ordered bases gives
$ g(a,t) = product_(i=0)^(t-1) frac(q^a-q^i,q^t-q^i) asymp q^(t(a-t)) quad (0<=t<=a). $
There are $asymp q^(j(m+n-j))$ matrices of rank $j$. Choose the $j$-dimensional row space and then $m$ rows spanning it. In particular a uniform matrix has nullity $a$ with probability $asymp q^(-a(m-n+a))$.

The mechanism is that a sum of low-rank matrices retains every subspace killed by all its terms. A uniform matrix rarely kills such a subspace. Comparing these two frequencies detects concentration of the sum distribution.

== A weighted lower bound
Let $X$ have any distribution on $D_k$ and let $S$ sum $r$ independent copies. For $0<=t<=n-k$ let $H_t (Y)=g(dim ker Y,t)$. A $t$-space $W$ in the kernel of every summand lies in the kernel of the sum. Write $b_W=pr(W subset.eq ker X)$. Since $sum_W b_W>=g(n-k,t)$, convexity gives
$ ex H_t (S) >= sum_W b_W^r >= g(n,t)^(1-r) g(n-k,t)^r >> q^(t(n-t)-r k t). $
For uniform $Y in G$ the rank count gives
$ ex H_t (Y)^2 asymp sum_(a=t)^n q^(-a(m-n+a)+2t(a-t)) asymp q^(-t(m-n+t)). $
The exponent drops by $(a-t)(m-n+a-t)$ from $a=t$. Let $S'$ be an independent copy of $S$. Applying Cauchy–Schwarz to $sum_y pr(S=y) H_t (y)$ now yields
$ Q pr(S=S') >= frac((ex H_t (S))^2,ex H_t (Y)^2) >> q^(t(m+n-2r k-t))=q^(t(m-n-t)). $
Maximize over $t$. Write each $b in B$ in one fixed way as $x_b+e_b$, with $x_b in D_k$, $e_b in T$. Apply this bound to $X=x_b$ for a uniform label $b$. Each sum of the $x_b$’s splits across at most $abs(r T)$ error sums. Cauchy–Schwarz loses at most that factor in energy, and merging equal final sums only increases energy. The bounds $N^r$ from identical tuples and $N^(2r)/Q$ from Cauchy–Schwarz complete the lower bound of Theorem 2.

== From matrices to integers
Let $C$ be the set counted in Theorem 1 and $B=Phi(C)$. Equal image sums are equivalent to equal digit totals modulo $p$ in each position, since the affine shift cancels. Each digit total in $[0,r(p-1)]$ has at most $r$ lifts from its residue. There are at most $r^(m n)$ integer sums per image sum. Hence
$ E_r (B) <= r^(m n) E_r (C) <= r^(m n) sum_(s<=r(Q-1)) f_r (s)^2 <<_A Q. $
The finite lower bound proves Theorem 1. For the entire prefix, its $r$-tuples have at most $r Q$ possible integer sums. Cauchy–Schwarz and the square-mean bound give at most $O_A (N_0)$ elements. For a basis its tuples represent at least $Q-O_A (1)$ integers below $Q$, giving the other direction.

#pagebreak()
= 2   Sharpness at a prescribed size

== The energy of a layer of fixed rank
Let $P_s (Z)$ be the collision probability for two independent sums of $s$ independent copies of $Z$. With any nontrivial additive character $psi$ of $bb(F)_q$, put
$ hat(mu)_Z (Xi) = ex psi (sum_(a,b) Xi_(a b) Z_(a b)), quad
P_s (Z) = frac(1,Q) sum_(Xi in G) abs(hat(mu)_Z (Xi))^(2s). $
The identity follows by orthogonality. The average of the character over frequencies is one for a zero difference and zero otherwise. For $1<=j<=k$ and uniform $X_j in R_j$ we claim
$ P_r (X_j)<< q^(Delta_j)/Q, quad Delta_j=max_(0<=t<=n-j) t(m+n-2r j-t), quad Delta_k=Delta. $

Take a uniform $m times j$ matrix $U$ and independently a uniform full-row-rank $j times n$ matrix $V$. At a frequency $Xi$ of rank $t$, averaging first over $U$ gives
$ hat(mu)_(U V)(Xi)=pr(Xi V^top = 0)=frac(g(n-t,j),g(n,j)). $
The row space of $V$ is uniform. This ratio vanishes for $t>n-j$ and is $O(q^(-j t))$ otherwise. Counting rank-$t$ frequencies bounds $Q P_r (U V)$ by a constant times $sum_(t=0)^(n-j) q^(t(m+n-t-2r j))$. Each $U$ has full column rank with probability bounded below. Conditional on full rank, $U V$ is uniform on $R_j$ by changes of bases. Conditioning all $2r$ left factors in the collision event costs a bounded factor, proving the claim.

== Choosing an error space
Take a uniform $h$-subspace $T$ of $G$. For fixed $T$, write $Z_T=X_k+e$ with $e$ independently uniform on $T$. The error difference is uniform on $T$. A fixed nonzero vector belongs to a random $T$ with probability $(q^h-1)/(Q-1)$. For $s=1,r$,
$ ex_T P_s (Z_T)=q^(-h)(P_s (X_k)+frac(q^h-1,Q-1)(1-P_s (X_k))). $
As $P_1 (X_k)=1/abs(R_k)$, Markov’s inequality gives one $T$ satisfying both
$ P_r (Z_T)<< frac(1+q^(Delta-h),Q), quad P_1 (Z_T)<< frac(q^(-h),abs(R_k)) + frac(1,Q). $
For $h>0$ we also ask that $T$ contain a matrix of rank at least $k$. A uniform nonzero vector of a uniform $T$ is uniform among all nonzero matrices. By the rank count the extra condition holds with probability tending to one, so taking four times each mean as the two Markov cutoffs suffices. For $h=0$ take $T={0}$.

#claim[WHY THE DIMENSION MATTERS][
At critical size $N_0$ each extra error dimension can save a factor $q$ up to the threshold $Delta$. The upper bound allows us to choose the subspace. The lower bound applies to every error set.
]

#pagebreak()
= 3   Sampling and the finite converse
Suppose each label of a finite population maps to a value in $G$. A uniform label has image distributed as $Z$. Different labels may give the same value. Sample in one of three ways, always with $L>=1$.

- Take $L$ independent samples with replacement.
- Choose a uniform subset of $L$ labels.
- Retain each label independently with the same probability and expected total $L$.

Count energy by indices of the resulting list, even when values coincide. In all three cases its expectation satisfies
$ ex E_r << L^r+ L^(2r) P_r (Z). $

== Partitions of an equality
Partition the $2r$ positions by common sample index in the first rule, or by common retained label in the other two. Each block has coefficient equal to its number of positions on the left minus its number on the right, reduced in the field. Let $a$ coefficients be nonzero and $b$ vanish. A vanishing block has at least two positions, so $a+2b<=2r$ even in small characteristic.

For independent samples there are at most $L^(a+b)$ assignments of distinct indices. Under the other rules, the probability of retaining $u=a+b$ specified distinct labels among $M$ is at most $(L/M)^u$, by successive conditional probabilities. After using this bound drop the distinctness restriction when counting satisfying assignments. In all three cases we get at most $L^u$ times the equation probability on independent copies of $Z$.

For $a>0$, character orthogonality and Hölder on the uniform frequency space bound this probability by $P_r (Z)^(a/(2r))$. Each nonzero coefficient acts by a permutation of frequencies. Complete the $2r$ Hölder factors with ones. When $a=0$ the probability is one. The contribution per partition is at most
$ L^(a+b) P_r (Z)^(a/(2r)) <= L^r (L^r P_r (Z))^(a/(2r)) <= L^r+L^(2r)P_r (Z). $
The number of partitions depends only on $r$. In this argument two retained labels with equal images still count separately. This distinction also matters when we construct a cover.

== Extracting a set of size N
For $h=0$ sample $N$ labels without replacement from $R_k$. The bound for $P_r (X_k)$ gives Theorem 2. For $h>=1$ use the chosen $T$ and take $2N$ independent samples of $Z_T$. Uniformly for $1<=N<=abs(R_k)$,
$ N P_1 (Z_T) << q^(-h)+abs(R_k)/Q << q^(-1)+q^(-(m-k)(n-k))=o(1). $
The expected number of equal pairs of sample values is at most $2N^2 P_1 (Z_T)=o(N)$. With probability tending to one there are at least $N$ distinct values. By Markov’s inequality the energy can simultaneously be kept within a constant factor of its bound. Discarding duplicates and surplus terms only reduces energy. This completes Theorem 2, since $abs(R_k)/N_0 asymp q^(k(n-k))$ tends to infinity.

#pagebreak()
= 4   Decomposing a target matrix
We prepare to prove Theorem 3. An edge is an unordered set of $r$ distinct labels. We need many candidate edges per target and upper bounds on how many of them can share prescribed labels.

== Targets of rank at least k
Fix $Y in G$ of rank $d>=k$. Decompose the row vector space as an ordered direct sum $bb(F)_q^n=W_1 ⊕ dots.c ⊕ W_r$, each summand of dimension $k$. Project each row of $Y$ onto the respective summands to get $Y=X_1+dots.c+X_r$. Keep only decompositions with every $X_i$ of rank $k$.

There are $abs(gl_n (q))/abs(gl_k (q))^r asymp q^(n(n-k))$ ordered decompositions before the restriction. For any one index the sum of the other $r-1$ spaces is a uniform $(n-k)$-space. Its annihilator is a uniform $k$-space in the dual. A projection fails to have rank $k$ only if this annihilator meets the annihilator of the row space of $Y$ nontrivially. The expected number of nonzero vectors in the intersection is
$ frac((q^k-1)(q^(n-d)-1),q^n-1). $
A nontrivial intersection contributes at least $q-1$ such vectors. Its probability is bounded above by this expectation divided by $q-1$, hence $O(q^(k-d-1))$. A union bound over the projections leaves a fraction tending to one. Each $W_i$ is recovered as the row space of $X_i$, so all terms are distinct. Forgetting the order divides the count by $r!$. We get $asymp q^(n(n-k))$ edges uniformly in $Y$.

== Fixing part of the decomposition
Fix $ell$ terms, $1<=ell<r$. If completion is possible their row spaces span a space of dimension $ell k$. The sum $Y'$ of the remaining terms is prescribed. Its rank $s$ is at least $k$, since a projection of its row space has dimension $k$. Put $b=(r-ell)k$. The remaining row spaces must span a $b$-space containing the row space of $Y'$. This gives at most $g(n-s,b-s)<<q^((b-s)ell k)$ choices. Splitting it into the remaining $k$-spaces costs $O(q^(b(b-k)))$ choices. The projections are then determined. Thus the number of completions is
$ << q^((b-s)ell k+b(b-k)) = q^((r-ell)k(n-k)-ell k s) <= q^((r-ell)k(n-k)-ell k^2). $

== Targets of rank between 1 and k − 1
If $Y$ has rank $1<=j<k$, work inside the matrices with columns in its column space, a copy of $bb(F)_q^(j times n)$. Take $r-1$ terms freely and set the last to make the sum $Y$. Each is marginally uniform, hence all have rank $j$ with probability tending to one. Each pair repeats with probability at most $q^(-j n)$, by freeing another term for pairs involving the last when $r>=3$. For $r=2$, $2 X_1=Y$ has at most one solution since $Y!=0$. Thus we have $asymp q^(j n(r-1))$ edges, and $ell$ fixed terms allow at most $O(q^(j n(r-ell-1)))$ completions.

#claim[SMALL CHECK   /   BINARY MATRICES][
For $m=n=4$ and $k=2$, there are 280 unordered direct sums into two planes. For targets of ranks 2, 3 and 4, respectively, exactly 48, 168 and 280 of them survive the projection test. The verifier counts the summands directly.
]
#pagebreak()
= 5   Achieving coverage

== A uniform probability bound
Suppose each target has $asymp q^(r D)$ edges and any $ell$ vertices lie together in at most $O(q^((r-ell)D-ell c))$ edges for $1<=ell<r$, with fixed $D,c>0$. Retain vertices independently with probability $rho=C(log q)^(1/r) q^(-D)$. Fix a target. Let $mu$ be the expected number of contained edges and $J$ the sum over ordered pairs of distinct overlapping edges of the probability of retaining both. By #ref(js)[Janson’s inequality, Theorem 8.1.2 in Zhao’s notes], the miss probability is at most $exp(-mu+J/2)$. We have $mu asymp C^r log q$. Splitting by exact overlap,
$ J << sum_(ell=1)^(r-1) q^(r D) binom(r,ell) q^((r-ell)D-ell c) rho^(2r-ell)
<<_C sum_(ell=1)^(r-1)(log q)^(2-ell/r) q^(-ell c) = o(1). $
All constants are uniform in the target. For sufficiently large fixed $C$, the miss probability is below $q^(-m n-1)$ for large $q$. A union bound gives simultaneous coverage with probability tending to one.

== Positive error dimension
Take the chosen $T$ for $h>=1$. Use vertices $(X,e) in R_k times T$ with image $X+e$. For a target $M$, at least $(1-k/q) q^h$ choices of $v in T$ make $M+v$ of rank at least $k$. Take $Y_0 in T$ with a nonvanishing $k$-minor. On each line parallel to $Y_0$ the corresponding minor is a polynomial of degree $k$ with nonzero leading coefficient.

Decompose $M+v$ by the first construction of Section 4. Assign errors summing to $-v$ in $q^(h(r-1))$ ways per edge. The labels determine $v=sum_i X_i-M$ and their images sum to $M$. The edge count is therefore
$ asymp q^h q^(n(n-k)) q^(h(r-1))=q^(r D), quad D=k(n-k)+h. $ Fixing $ell$ labels leaves at most $q^h$ choices of $v$ and $q^(h(r-ell-1))$ error assignments per matrix completion. The total multiplier for each overlap is at most $q^(h(r-ell))$. Section 4 therefore gives the required exponent with $c=k^2$. The expected number of selected labels is $asymp N_0 (log q)^(1/r)$. Sections 2 and 3 bound their expected energy by $O(Q(1+q^(Delta-h))(log q)^2)$. Markov’s inequality permits simultaneous constant-factor bounds and coverage. Janson’s inequality is applied to distinct labels, so coincidences of their images cause no independence issue. Passing to the image set preserves coverage and only decreases the counts.

== Zero error dimension
Include zero. Sample independently in $R_j$ with $D=j(n-k)$ for $1<=j<=k$. For rank at least $k$ use layer $k$, $c=k^2$. For rank $1<=j<k$ use layer $j$ and $c=j k$ by Section 4, since $j n(r-1)=r D$ and $j n(r-ell-1)=(r-ell)D-ell j k$. The expected layer size is
$ L_j asymp q^(j(m+k-j))(log q)^(1/r)=N_0 q^(-(k-j)(m-j))(log q)^(1/r). $
It remains to compare layer energies and combine them.

#pagebreak()
= 6   The exponent and a concrete case
For $0<=t<=n-j$, put $u=min(t,n-k)$. Then $t-u<=k-j$ and
$ t(m-n-t)-u(m-n-u) <=(k-j)(m-n), quad m-j-t>=m-n. $
Subtracting $2r(k-j)(m-j)$ from $t(m+n-2r j-t)$ thus gives at most $Delta$. Maximizing over $t$ yields $Delta_j-2r(k-j)(m-j)<=Delta$. Writing $B_j$ for the selected subset of layer $j$, Sections 2 and 3 give
$ ex E_r (B_j) << L_j^r + L_j^(2r) q^(Delta_j)/Q << Q q^(Delta) (log q)^2. $
The $2r$-th root of energy is the $L^(2r)$ norm of the unnormalized character sum with uniform measure on frequencies. The triangle inequality controls the union by adding these roots. There are only $k+1$ layers including zero. Markov’s inequality as before proves Theorem 3.

== Sharpness on one integer interval
For $q=p$ prime take $T={0}$ and $N=floor(p^(m k-Delta/(2r)))$ in Theorem 2. Pull the set back to $C subset.eq [0,Q)$ by $Phi$. For a fixed integer sum with digits $s_i$, incoming carry $c_i$ and $c_0=0$, the digit total before carrying is $s_i+p c_(i+1)-c_i$. Each outgoing carry has at most $r$ values. Thus at most $r^(m n)$ image sums are possible per integer sum, and $E_r (C)<=r^(m n) E_r (B)=O(Q)$. This matches the exponent in Theorem 1 for energy on a single interval. No coverage is asserted.

#claim[ORDER THREE   /   SIX ROWS AND THREE COLUMNS][
For $m=2 n$ the maximum is $floor(n^2/4)$ since $n-k>=n/2$. In particular $r=3$, $k=1$ gives $Delta=2$. Among the first $p^(18)$ integers, a basis with the desired energy has $asymp_A p^6$ elements. At most $O_A (p^(17/3))$ of them can have digit matrix of rank at most one, even after an invertible affine change of coordinates.
]

== Credits and checks
#ref(fc)[Formal Conjectures, problem 1192] records Ruzsa’s order-two theorem and the Erdős–Rényi density result without coverage. See the #ref(ep)[Erdős Problem a Day report] for prefix energies. #ref(cd)[Cinna Davis and OpenAI Codex] study errors around quadratic images with critical input dimension. Here we permit arbitrary selections from a rank variety of dimension $k(m+n-k)>m k$. We use #ref(js)[Janson’s inequality] only for coverage.

The command #raw("python -I verify.py") in the accompanying repository checks six finite examples, tests both collision identities over 255 binary lines and enumerates small decompositions. One example uses 190 binary matrices supported on at most one column. Its triples cover all 262,144 matrices, with energy 5,644,419,040. These counts illustrate the difference between coverage and low energy.

#ui[Josepho    /    Development and code by ChatGPT (OpenAI, GPT-6 in Codex). A second instance of the same model reviewed the proof. No human peer review or formal verification is claimed.]
