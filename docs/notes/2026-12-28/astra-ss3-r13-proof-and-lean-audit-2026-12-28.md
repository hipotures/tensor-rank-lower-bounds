# Referee report on the length-12 obstruction and ternary length-13 geometry

28 December 2026 · Static source audit · Ordinary tensor rank

**Decision.** Accept $R_F(\mathrm{ss3}),R_F(\mathrm{sw3})\ge13$ for every field with $2\ne0$, subject to the one-line repair at A115 below. The exchange proof survives base extension, including to $\overline{\mathbb F}_3$. The short ternary proof also gives $R_{\mathbb F_3}(\mathrm{ww3})\ge13$. A singular parameter with an invertible `ww3` slice defeats the proposed identical general-field proof. The length-13 incidence lemma is sound. **A further argument below excludes the scalar as a weight-three word for `sw3` at length 13 over $\mathbb F_3$**, even though it really is a minimum slice. This last assertion is an additional paper result.

A denotes `work/astra-char0-lower-bounds-2026-12-28.md` §2 and B denotes `work/astra-tcb-and-f3-tightening-2026-12-28.md` §2.6. Numbers following A or B are source lines. Lean paths below are relative to `formal/StructuredMM/LowerBounds/`. The Rust comparison concerns the requested raw tensors in `crates/frontier-orch/src/tensor.rs`. I used static inspection and deductions only. No build, solver, certificate replay, run-status query or independent kernel check was performed. No border-rank bound follows.

## 1. Slices and length 12

Write $W=\{\text{diagonal}+\text{skew}\}$, $S=\mathrm{Sym}_3$, $\mathcal B=S$ or $W$, and $N=\mathcal B^\perp$ for entrywise pairing. Distinguish the $6\times6$ slice $C_X$ from the $9\times r$ matrix $C$ of output factors. With $A\in S$, $B\in\mathcal B$,
\[
 C_X(A,B)=\mathrm{tr}(X^t AB),\qquad z(X)=C^t\mathrm{vec}(X).
\]

### Preliminary lemmas

- **A90, concision — AIRTIGHT.** Both spaces contain $I$, so neither input has a kernel. Products $E_{ii}B$ span the whole $i$th row independently. This proves flattening ranks $6,6,9$ and injectivity of $X\mapsto C_X$. In any decomposition $C_X=\sum z_\nu(X)a_\nu b_\nu^t$, the injectivity passes to $z$. Full row rank of $C$ is a consequence.
- **A92, evaluation and rank-one uniqueness — AIRTIGHT.** For $v\ne0$ the skew images of $v$ fill $v^\perp$ by solving in a coordinate $v_i\ne0$. Then $v^t E_{ii}v=v_i^2\ne0$, even for isotropic $v$. The transpose preserves $W$. Symmetric evaluation is onto by extending $v$ to a basis and prescribing one row of a bilinear form. For $uw^t\in W$ nonzero, the equations $u_iw_j+u_jw_i=0$ force equal supports and opposite ratios $w_i/u_i$ at any two supported indices. Three indices would force $2w_i/u_i=0$. Thus either line determines the other when it exists. In $S$ the two lines coincide. The fixed-$B$ kernel in $S$ has dimension $(3-r)(4-r)/2$ for $\mathrm{rank}(B)=r$. For rank-two $A$ the kernel in $W$ consists of $uw^t$ with $u$ spanning $\ker A$, of dimension one for support one or two and zero otherwise. The other input ranks follow by evaluation or invertibility.
- **A94,100, pencils — AIRTIGHT.** On the input side each off-diagonal variable contributes a column with its two corresponding diagonal forms up to signs, hence costs their span dimension. The two examples cost $3+3\cdot2=9$ and $2+2+1+1=6$, attained also by output flattening. On the output side the off-diagonal coefficients are $x_i+x_j$ and $x_j-x_i$ respectively for $i<j$. At $I$ they are $2$ and $0$. The stated associates in characteristic three cause no change in a polynomial in three independent diagonal variables.

### A102–109, formula (1) — AIRTIGHT

The coefficient of $B$ is $A^tX=AX$ on $S$. Use the auxiliary endomorphism between nine-dimensional spaces
\[
 A\longmapsto(A-A^t,\,AX\bmod N).
\]
The first projection is onto with kernel $S$, so fixed basis choices give its determinant as a nonzero constant times $\det C_X$. Work over the rational function field in nine indeterminates over the actual ground field. The first change $A\mapsto Y=AX$ has determinant $(\det X)^3$ by rows. Eliminating the quotient projection leaves on $Y\in N$ the first component
\[
 YX^{-1}-X^{-t}Y^t=X^{-t}(X^tY-Y^tX)X^{-1}.
\]
Congruence acts on alternating forms by the exterior square of the dual pullback, with eigenvalue products $\lambda_i^{-1}\lambda_j^{-1}$ for eigenvalues of $X$. Each occurs with exponent $-2$ in the product over pairs. Triangularization after extension suffices, with no semisimplicity assumption. Hence $(\det X)^3(\det X)^{-2}=\det X$. Clearing the identity in the fraction field gives the polynomial identity in the original polynomial ring. On diagonal $X$, $g$ is proportional to $\prod_{i<j}(x_i+x_j)$ or $\prod_{i<j}(x_i-x_j)$, respectively. Both products are nonzero in $\mathbb F_3[x_1,x_2,x_3]$. There is no need for three distinct nonzero ternary entries. For $S$, writing a skew matrix as the alternating form $(p,q)\mapsto\det[d,p,q]$ gives the induced map $d\mapsto(\mathrm{tr}(X)I-X)d$ by the linear coefficient of the determinant. No division by three occurs.

### A113–117, classification and intersections

1. **Rank one and intersections — AIRTIGHT.** For $X=uv^t$, $C_X=(Au)^t(Bv)$ as a pairing, of rank three with spaces $H_u,J_v$. Evaluation on $A=zz^t$ identifies $S^*$ with quadratics by the six separate monomials. The intersection for independent $u,u'$ is exactly the product line $uu'$. For independent $v,v'$ joint evaluation has kernel consisting of matrices with all rows in the fixed annihilator line of their span. Rank-one uniqueness bounds its dimension by one. Thus $\dim(J_v+J_{v'})\ge5$ and the intersection has dimension at most one.
2. **Rank two, including `sw3` — AIRTIGHT.** The right kernel condition is $BX^t$ skew. For $L(B)=BX^t$, $\ker L$ has dimension at most one by the same fixed-row argument. Every member of $\mathrm{im}(L)\cap\mathrm{Skew}_3$ kills the line $\ker X^t$, so descends as an alternating form on a two-dimensional quotient. Its space has dimension at most one. The total nullity is at most $1+1=2$, giving rank at least four.
3. **Invertible `ss3` — AIRTIGHT.** Nullity at most three is immediate. Equality would give $KM+M^tK=0$ for every skew $K$, $M=X^{-t}$. The alternating identification above forces $M=\mathrm{tr}(M)I$. Taking traces gives $2\mathrm{tr}(M)=0$, also in characteristic three, contradicting invertibility.
4. **Invertible `sw3`, A115 — REPAIRABLE GAP.** Membership $KM\in W$ imposes no zero-diagonal condition. For example $K=E_{12}-E_{21}$ and $M=I+E_{21}$ give $KM=K+E_{11}\in W$. Replace the disputed inference by the following. *For distinct $i,j,k$, take $K=E_{ik}-E_{ki}$. Then $0=(KM)_{ij}+(KM)_{ji}=M_{kj}$. This kills every off-diagonal entry. For diagonal $M$, take $K=E_{ij}-E_{ji}$ to get $M_{jj}=M_{ii}$.* Thus equality forces an invertible scalar, and conversely $C_I$ is the identity pairing on diagonal coordinates with the other coordinates killed. For $H_u$ to give a diagonal functional requires $p_i u_j+p_j u_i=0$ for all unequal indices, of solution dimension at most one by A92. For $J_v$ the condition is $q_i v_j-q_j v_i=0$, so $q\parallel v$. The projective point $[I]$ lies outside the closed Segre. This is a set-theoretic classification, with no claim about scheme multiplicities.
5. **A117, two slices and pencil cost — AIRTIGHT after the repair.** Distinct projective minimum slices differ on at least one Segre factor or involve the scalar. In either event at least one intersection has dimension at most one. In a length-at-most-four cover of an injective two-dimensional pencil, discard any identically inactive term. Killing any remaining coefficient leaves rank at least three, so there must be exactly four terms and no two coefficients proportional. Killing two different coefficients in turn gives two independent rank-three slices, each a basis expansion on both sides with two shared terms. This contradicts the intersection bound. Killing seven independent output coefficients leaves a pencil, giving $7+5=12$. Killing eight leaves $8+3=11$. Independence is available by output concision.

### A123–127, the ternary shortcut — AIRTIGHT after the repair

Pad any shorter list by zero terms to length 12. The previous concision argument still gives a nine-dimensional code $Z=\mathrm{im}(C^t)$, and for $X\ne0$,
\[
 3\le\mathrm{rank}(C_X)\le\mathrm{wt}(z(X)).
\]
Choose the rows of $P$ to be a basis of $\ker C$. Orthogonality and dimension give $\ker P=Z$, even if the code intersects its orthogonal complement. No zero or proportional check columns can occur, as these would give words of weight one or two. Four distinct collinear points would give two triples sharing two indices. Any two columns in a triple are independent, so each dependence has all three entries nonzero. The different supports give independent words and parameters. Rank three forces independence of the three active factors on each side, even if zero terms were allowed elsewhere. Both intersections would have dimension at least two. This contradiction proves no four collinear. In $\mathrm{PG}(2,3)$ there are 13 points and 13 lines, four points per line and four lines through the omitted point. All nine other lines survive intact. This proves the ternary bound for both tensors without a minimality hypothesis or a nonvanishing convention on the terms.

### A129–169, the exchange argument

**Step 1a, simultaneous basis and special planes, A129 — AIRTIGHT.** Extend to an algebraic closure, where the pencil bound and the preceding geometric code constraints still hold. Here only the no-four argument is used, without the ternary count. The determinant expansion has summands $\det A_E\det B_E\prod_{i\in E} z_i$ for the two factor matrices. A nonzero polynomial sum has a nonzero summand. For *any* simultaneous basis $E$, any four check columns have rank three. Consequently $\dim D_E=6-3=3$, and after fixing any two coordinates the other four solve all three check equations. This proves pairwise independence of the six restricted forms $\ell_i$. In the two factor bases the determinant on $D_E$ is their product up to a unit. Thus neither cubic restricts to zero. Both are homogeneous of degree three and the six factors are distinct, so unique factorization gives a unique partition according to $\det X$ and $g$ without genericity.

**Step 1b, vertices and orders, A131 — AIRTIGHT.** At the meet of two first lines $X\ne0$ is singular and $\mathrm{rank}(C_X)\le4$. Use the order of the first nonzero homogeneous part in the **ambient nine variables**. For a matrix of corank $c$ the determinant has order $c$ under free matrix perturbations by reduction to $\mathrm{diag}(I,0)$ and expansion in the missing block. Under a linear restriction it has order at least $c$. Orders of nonzero products add. For rank-two $X$, $\mathrm{ord}_X\det X=1$ and $\mathrm{ord}_X\det C\ge2$. For rank-one $X$ these are $2$ and at least $3$. Hence $g(X)=0$ in both cases. This avoids factorial derivatives entirely. In fact at rank one $D'\mapsto v(u^tD')-(D'^tu)v^t$ has image dimension at most two, another direct proof. Rank at most one of this auxiliary map would give order at least two for $g$, impossible at a vertex once its restriction has a single simple vanishing factor. No global simplicity of $g$ on the Segre is needed.

At most three entries vanish by distance. Hence exactly two first entries and one remaining entry vanish. Diagonality gives rank three, and singularity rules out the scalar. The classification forces rank one. Concurrence of the first lines would give four zeros. A remaining line through two vertices would equal a first line. Thus the remaining lines are assigned bijectively to the opposite vertices.

**Step 1c, uniqueness of (2), A133–138 — AIRTIGHT.** Name each nonvanishing private entry $d_i$ and the remaining entry vanishing at vertex $k$ by $e_{ij}$. Then $T_i=\{d_i,e_{ij},e_{ik}\}$, uniquely up to simultaneous relabeling. The private coordinates prove the vertices span $D_E$. Writing its matrices as $U\mathrm{diag}(t_i)V^t$ shows both $U,V$ invertible by the nonzero restricted determinant. Rank then counts nonzero $t_i$. Only the three vertices have rank one. This statement concerns parameters. There may be another rank-three *slice* for `sw3`. Indeed after the normalization below $\sum_i u_i v_i^t=I$.

**Step 2, A140–159 — AIRTIGHT.** Each triple has two bases of functionals represented by $p,q$ at $u_i,v_i$. Surjectivity gives $P_i\mathrm{diag}(z_{T_i})Q_i^t=I$ for the vector columns, so the pairings $p^t q$ vanish precisely off matching positions. Intersecting $H_{u_i},H_{u_j}$ gives $p_{ij}\sim u_j$. Rescale the representations of the same right functional to get
\[
 D=q_{ij}v_i^t-q_{ji}v_j^t\in N.
\]
Independence of $v_i,v_j$ excludes zero. In either skew or symmetric hollow $N$ a nonzero entry gives an invertible principal two-by-two block. Thus $D$ has rank exactly two. Its column and transposed row spaces agree, giving $\langle q_{ij},q_{ji}\rangle=\langle v_i,v_j\rangle$. Both $q$'s kill $u_k$ by pairing with the other shared position. Running over pairs yields $v_i^tu_j=\delta_{ij}$ after scaling, since the two triples are bases.

The input $B_i$ dual to $b_{d_i}$ kills $v_j,v_k$ by the other triples, so equals $h_i u_i^t$ with $h_i=B_i v_i\ne0$. The two independent $q_{ij},q_{ik}$ annihilate $h_i$ and the private $p$, identifying those directions. Express $q_{ij}=\alpha v_i+\beta v_j$. Matching gives $\beta\ne0$. If $v_i^th_i=0$ then $v_j^th_i=v_k^th_i=0$, impossible. Thus $h_i$ avoids all $u_j$ with $j\ne i$. Two parallel $h$'s would contradict uniqueness of the other line of a rank-one member of $\mathcal B$. Consequently $a_{d_i}\sim u_i h_i$ and $a_{e_{ij}}\sim u_i u_j$. Two private quadratics share nothing, a private and shared pair meet precisely at an incident index, and two shared positions meet at their common index. A repeated factor $h_i\sim u_i$ changes none of these statements.

**Step 3, A161 — AIRTIGHT.** A vertex triple for a neighboring basis avoiding the newcomer is supported on $E$, hence belongs to $D_E$ and is an old vertex by rank-one uniqueness. A triple using the newcomer has two old quadratics in one $H_u$. They share a divisor, so an old triple contains them. Their two distinct check points determine a line containing both third points, including a removed old point if necessary. Four collinear points are forbidden globally. The three distinct old triples cover $E$, so they cannot all avoid the removed index. The scalar never serves as a vertex.

**Step 4, A163–169 — AIRTIGHT.** Relative to $E$, a nonzero product of the two coordinates at position $s$ would permit replacement in both bases at $s$. Every outside outer product therefore has zero diagonal. A dependence among the twelve products would eliminate one by modifying linear coefficient forms, contradicting the pencil bound. The six outside products are independent modulo diagonal matrices. The check columns on $E$ span three dimensions, so any outside values can be prescribed. In particular diagonal erasure $O$ has six-dimensional image on the slices and contains each outside rank-one product individually. Only one such product is needed.

Choose $O(C_X)=ab^t\ne0$. Subtract $\sum x_{ii}u_i v_i^t$ in $X=U x V^t$. These slices are diagonal, so the erased image persists and now $x_{ii}=0$. Duality gives $S_i\sim v_i v_i^t$ at the private position since $S_i u_j=S_i u_k=0$. For fixed nonzero scale $c_i$,
\[
 C_X(S_i,B)=c_i(v_i^tX)(B^tv_i),\quad
 C_X(A,B_i)=(Xu_i)^tAh_i,\quad
 C_X(S_i,B_i)=c_i(v_i^th_i)x_{ii}=0.
\]
Erasure therefore preserves every private row and column in full. Surjectivity identifies $a_{d_i}^{\rm coord}\ne0$ exactly with row $i$ of $x$ nonzero and $b_{d_i}^{\rm coord}\ne0$ exactly with column $i$ nonzero. The two sets are disjoint by the zero diagonal of $ab^t$. Neither is empty since $x\ne0$. On three indices at least one is a singleton, allowing even the single-entry case. Thus $\mathrm{rank}(X)=1$.

Now $C_X=ab^t$ plus diagonal terms only on shared positions. On each side the private nonzero coordinate makes the extra vector independent of all shared coordinate vectors. Hence rank is exactly one plus the number of nonzero shared diagonal terms, regardless of other zero entries. Rank three forces exactly two, say $e_{ij},e_{ik}$. Both corresponding coordinate vectors belong to the column space and both right ones to the row space, by full column rank of the two three-column factor matrices. For $X=uv^t$ the intersection bounds give $u\parallel u_i$, $v\parallel v_i$. This forces $x_{ii}\ne0$, the contradiction.

**A171–177, scope — AIRTIGHT.** At length 13 the check rank can be four on $E$, leaving only a projective line. The vertex argument no longer follows. The proof excludes ordinary lengths through 12 and makes no decision about length 13. The implications concerning dyadic rank use the stated upper bound as a premise outside this audit.

### The `ww3` control

**Evaluation, minimum slices, intersections and the ternary exclusion — AIRTIGHT with the following substitutions.** The product is $AB$ with $A,B\in W$. At $uv^t$ the evaluation is $(A^tu)^t(Bv)$, so the left space uses $A^tu$. Both intersection estimates follow by the joint-evaluation proof for $W$ and $W^t=W$. The new kernel condition is $BX^t\in N_0$, the symmetric hollow space. For rank-two $X$, $\ker L$ still has dimension at most one. A hollow symmetric matrix with entries $(d_{12},d_{13},d_{23})$ killing $w\ne0$ satisfies the system with matrix
\[
 \begin{pmatrix}w_2&w_3&0\\w_1&0&w_3\\0&w_1&w_2\end{pmatrix}.
\]
It has rank at least two by a minor $\pm w_i^2$ and determinant $-2w_1w_2w_3$. Taking $w$ in $\ker X^t$ gives slice rank at least four. For invertible $X$, equality at rank three would require $DM\in W$ for every $D\in N_0$, $M=X^{-t}$. Testing $D=E_{ik}+E_{ki}$ at $(i,j),(j,i)$ for distinct indices forces $M_{kj}=0$. Then all diagonal pairs sum to zero, impossible for invertible $M$ in odd characteristic. Thus only the Segre gives rank three. Concision again follows by row selection. The plane proof applies verbatim once these lemmas are supplied.

**Formula (1) and the identical all-field exchange proof — FATAL COUNTEREXAMPLE to the extension.** Take
\[
 X=\begin{pmatrix}1&0&-1\\0&1&-1\\-1&-1&2\end{pmatrix}.
\]
It has rank two and both kernels are spanned by $(1,1,1)^t$. The displayed hollow system is invertible. Hence a kernel element must satisfy $BX^t=0$, forcing every row of $B$ onto the all-ones line. Rank-one uniqueness with the full-support obstruction in $W$ gives $B=0$. Thus $\det C_X\ne0$ although $\det X=0$, including modulo three. Simultaneous bases still exist, but the cubic partition in Step 1 fails as an inference. Also $zz^t$ generally lies outside $W$, so the left quadratic-divisor argument lacks its premise. This counterexample concerns the method. It gives no length-12 decomposition. The general pencil bound 12 and ternary bound 13 survive.

## 2. Length 13 over the ternary field

### B236–240, incidence and every triple — AIRTIGHT

For an actual length-13 decomposition, take $P$ of size $4\times13$ with rows a basis of $\ker C$. The code proof above is independent of minimality. It gives 13 distinct projective points, no four on a line, and $\ker P=\mathrm{im}(C^t)$. An arbitrary check matrix unrelated to $C$ would give no such conclusion.

There are $(3^4-1)/2=40$ points and as many planes by duality. A plane contains $(3^3-1)/2=13$ points. Planes through a point correspond to hyperplanes of the three-dimensional vector quotient, hence number 13. Lines have four points, each plane has four lines through any of its points, and the space has $\binom{40}2/\binom42=130$ lines. In a plane a hypothetical five-arc uses all four lines through each selected point as secants. No line can then be tangent. The lines through an external point partition the five selected points into pairs, impossible. Four are attained by the three coordinate points and $[1:1:1]$. Thus $13\cdot13=169>160=40\cdot4$ forces a collinear triple.

For **each** triple, the selected columns have rank two, giving a unique projective dependence with all three coefficients nonzero. Extend by zeros to get $z\in\ker P$. There is a unique $x$ for a fixed representative $z=C^tx$. Its slice has rank at least three by $x\ne0$ and at most three by support. Weight below three is impossible for any nonzero $x$. Distinct triples give distinct projective parameters. The local classification gives $uv^t$, or $[I]$ for `sw3` as an additional candidate. A scalar slice genuinely has a three-term diagonal expansion. The incidence argument alone does not eliminate it from an individual triple.

Even without the next result, **some rank-one parameter is forced**. In each plane containing $m$ selected points, deleting one point per collinear triple leaves an arc, so $m-4$ is at most the number of triples there. Summing gives $9\le4t$ for $t$ triples in space, since a line is in four planes. Thus $t\ge3$ and at most one parameter is scalar. The 169 projective rank-one choices already cover the existential branch. This does not fix a term triple or allow independent rescaling of $P$ columns with $C$ fixed.

### Additional lemma — AIRTIGHT. No scalar weight-three word for `sw3` at length 13

This strengthens the local implication using all thirteen positions. Suppose $z(I)$ has support $D$ of size three. Write $M_s=a_s b_s^t$. Both sets of factors on $D$ are bases of the diagonal coordinate spaces $D_A,D_B$ because $C_I$ is the rank-three identity pairing there. They are dual up to scaling in diagonal coordinates. The three check points span a two-dimensional vector space $L$. No outside point lies on that projective line.

**Pair reduction.** Project the other ten check columns to the two-dimensional quotient $\mathbb F_3^4/L$ and group by projective direction, at most four groups. For any pair $p,q$ in one group, some combination with both coefficients nonzero lies in $L$. Complete it on $D$ to a word $z(X)$, unique modulo $z(I)$ up to choosing its scale. Write $M=z_p M_p+z_q M_q$. Then $C_X-M\in D_A\otimes D_B$.

Restrict $B$ to skew matrices. The resulting map from the three-dimensional skew space has rank at most two, so some nonzero skew $K$ satisfies $KX^t$ skew. Its image is contained in $\mathrm{im}\,K$. All skew matrices with image in that plane are multiples of $K$, since they kill the fixed line $(\mathrm{im}\,K)^\perp$. Hence $KX^t=\lambda K$, and $X-\lambda I=Y=uv^t$ has rank one. Indeed its transpose has image in $\ker K$, and the nonzero outside coefficients exclude zero. Put
\[
 \Delta=C_Y-M=\sum_{s\in D} z_s(Y) M_s\in D_A\otimes D_B.
\]

**The pair selects one diagonal position.** Projecting the left factor modulo $D_A$ leaves rank $3-\dim(H_u\cap D_A)\ge2$ in $C_Y$. It equals the same projection of $M$, of rank at most two. The right quotient by $D_B$ gives the same conclusion for $J_v$. Thus $M$ has rank two. The right quotient preserves its full column space, which therefore lies in $H_u$. The left quotient similarly places its row space in $J_v$. Consequently $\Delta$ is nonzero and belongs to
\[
 (H_u\cap D_A)\otimes(J_v\cap D_B),
\]
a product of lines. In the two diagonal bases its rank equals the number of nonzero $z_s(Y)$ on $D$. Exactly one occurs, say $s$. Thus $p,q,s$ are collinear, and $a_s,b_s$ span the respective intersections.

At least one group contains three points. Its three pairs must select three different $s$'s, since two pairs sharing a point and the same $s$ would give four collinear points. Hence **every** $s\in D$ is realized.

**A single triangular order for all pairs.** Write $e_1,e_2,e_3$ for the diagonal coordinates and set $e_0=0$. For any selected $s$, the left diagonal vector has entries $p_i' u_i$ where $p_i'u_j+p_j'u_i=0$ for $i\ne j$. Thus $u$ has support one or two. In the first case $a_s\sim e_i$, in the second $a_s\sim e_i-e_j$ since both nonzero squares equal one in $\mathbb F_3$. On the right $b_s\sim(v_i^2)_i$, the indicator of the support of $v$. These descriptions determine the supports from $s$ alone.

View the three left directions as edges $\{i,j\}$ on $\{0,1,2,3\}$, using $\{0,i\}$ for a singleton. They form a tree since a cycle gives a signed dependence and three independent edges on four vertices must connect. Root at 0. Extend the right indicator by zero at 0. Duality of the diagonal bases says its difference across every other edge is zero and across its own edge is nonzero. It therefore indicates precisely the component away from 0 on deleting its own edge. Order the three nonroot vertices with parents before children. For every pair, $u$ is supported on the nonroot endpoints of its edge and $v$ on the subtree of its child. Thus every $Y=uv^t$ is upper triangular in this **same** order.

**Dimension contradiction.** Within each nonempty group choose a base point and pair it with every other member. For $g\le4$ groups the $10-g\ge6$ resulting words are independent modulo $z(I)$, since each nonbase outside coordinate occurs in just one word with nonzero coefficient. Yet their parameters modulo $I$ lie in the upper triangular space modulo scalars, of dimension $6-1=5$. This contradiction excludes $[I]$ for every triple under the stated length and field hypotheses. It uses no division by $\mathrm{tr}(I)$, which vanishes here. The proof does not exclude length 13 itself.

B238's deletion bounds also follow. The shortened code supported on any pair is zero, and on any four positions it has dimension at most one by check rank at least three. Restriction to the surviving coordinates thus has rank nine or at least eight respectively. B242–250 correctly separates such implications from formal coverage of a search.

## 3. H7 source inventory and Lean route

### Proof boundary

All names are in `StructuredMM.LowerBounds`. `Certificates.lean:1` imports `StructuredTensors.lean:1`, which imports `Reductions.lean:1`, which imports `Algebra.lean`. The latter defines its own `CRing` and `CField` at 12–31, `F3 := Fin 3` and its field operations at 275–297, and the rational quotient `Q` at 299–329. `Algebra.lean:519–540` defines a tensor as a curried array on three `Fin` types, and `HasRank R T r` as a list of exactly `r` terms whose sum agrees entrywise. Zero factors are allowed. `RankGE R T k` means `∀ r, HasRank R T r → k ≤ r`. A `HasRank` theorem alone is an upper bound. `mapTensor` is entrywise (562–564), `intToF3` and `intToQ` start at 614 and 635, and `liftInt` uses `intToRing` (`StructuredTensors.lean:153–154`).

**Static status — AIRTIGHT as an inventory of source declarations.** No active `sorry`, `admit`, `axiom` or `native_decide` found in the allowed Lean files. Relevant textual hits are comments. Ordinary `decide` is used extensively, including for nontrivial certificate equalities. There are also proof terms, rewrites and `omega` calls. This statement does not certify elaboration, successful reduction within resource limits, or a transitive `#print axioms` result.

### `kg3`

Exact statements from `Certificates.lean:393–394` (proof 395–400), 1097–1100, 1116–1118 and 1122–1124, respectively, with the first proof body omitted.

~~~lean
theorem kg3_charNe2_rank_ge_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : RankGE K (liftInt K kg3) 14

theorem kg3_charNe2_exact_rank_14 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) :
    HasRank K (liftInt K kg3) 14 ∧ RankGE K (liftInt K kg3) 14 :=
  ⟨kg3_charNe2_hasRank_14 h2, kg3_charNe2_rank_ge_14 h2⟩

theorem kg3_f3_exact_rank_14 :
    HasRank F3 (mapTensor intToF3 kg3) 14 ∧ RankGE F3 (mapTensor intToF3 kg3) 14 :=
  ⟨kg3_f3_hasRank_14, kg3_f3_rank_ge_14⟩

theorem kg3_Q_exact_rank_14 :
    HasRank Q (mapTensor intToQ kg3) 14 ∧ RankGE Q (mapTensor intToQ kg3) 14 :=
  ⟨kg3_Q_hasRank_14, kg3_Q_rank_ge_14⟩
~~~

- **Lower proof.** `Certificates.lean:332–361,362–391` supply `kg3_k1_rowM_int` and `kg3_k1_colN_int`. Lines 395–400 use `rankGE_sparse_koszul_m0_charNe kg3 2 h2` with the full 27 row and column pairs, bounded indices by `decide` and the final check by `decide`. `StructuredTensors.lean:840–846,922,996–1020` check the Koszul entries and $MN=2I$, then transport the scaled inverse. `Reductions.lean:1033–1046` gives the bound $(27+1)/2=14$ by two matrix terms per tensor term. `Certificates.lean:402–403,408–409` specialize to `kg3_f3_rank_ge_14` and `kg3_Q_rank_ge_14`. The former uses the private `intToRing_F3_two_ne_zero` (217–218, rewrite and `decide`), the latter `intToRing_Q_ne_zero 2 (by omega)`. The lift equalities are at `StructuredTensors.lean:457,511` and rational nonvanishing at 913. `Certificates.lean:405–406` also gives `kg3_int_rank_ge_14 : RankGE Int kg3 14` by reduction.
- **Upper proof.** `Certificates.lean:1017–1033` defines `kg3_Q_r14_terms`. Lines 1035–1037 give `kg3_charNe2_hasRank_14` with exactly the generic binders and hypothesis above and conclusion `HasRank K (liftInt K kg3) 14`. The call `hasRank_charNe_of_sparse kg3 2 h2 kg3_Q_r14_terms (by decide)` checks an integer sum equal to twice the tensor (`StructuredTensors.lean:1272–1289`). Lines 1039–1040 and 1043–1044 give `kg3_Q_hasRank_14` and `kg3_f3_hasRank_14` by lifting. The exact theorems pair these proofs directly. They make no SAT assumption.

### Coordinates, including the three absent declarations

`StructuredTensors.lean:25–52,58–75,84–85` and `tensor.rs:90–119,121–152,154–216` agree. For zero-based $a=\min(i,j),b=\max(i,j)$ set $p=a(2n-a-1)/2$. Symmetric and skew-diagonal indices are $p+b$, strict skew indices $p+b-a-1$ only for $a<b$. The symmetric sign is always positive. Both skew kinds negate below the diagonal, with diagonal included positively only for the skew-diagonal kind. General entries have index $in+j$. Thus the six coordinates at $n=3$ run $00,01,02,11,12,22$ and strict skew at $n=4$ runs $01,02,03,12,13,23$.

For full products the coefficient at $(\alpha,\beta,in+k)$ is $\sum_j A_{ij,\alpha}B_{jk,\beta}$. For the transposed products it is $\sum_j A_{ij,\alpha}B_{kj,\beta}$ at packed $(i,k)$ with $i\le k$. The inputs are independent even for equal kinds. Rust adds signed products into the same key, omits zero totals, and Lean sums the same contributions with zero for absent terms. These formulas compare every coordinate, including cancellations.

| Tensor | `StructuredTensors.lean` definition or proposed right-hand side | `tensor.rs` selector | Finding |
|---|---|---|---|
| `kg3` | 99, `ofSpec (TP_spec 3 .skew .general) 3 9 9` | 127 | Exact |
| `st3` | 103, `ofSpec (T_spec 3 .symm true) 6 6 6` | 147 | Exact |
| `wt3` | 104, `ofSpec (T_spec 3 .skewDiag true) 6 6 6` | 149 | Exact |
| `kt4` | 124, `ofSpec (T_spec 4 .skew true) 6 6 10` | 148 | Exact |
| `ss3` | absent, `ofSpec (TP_spec 3 .symm .symm) 6 6 9` | 134 | Generic instance matches |
| `sw3` | absent, `ofSpec (TP_spec 3 .symm .skewDiag) 6 6 9` | 136 | Generic instance matches |
| `ww3` | absent, `ofSpec (TP_spec 3 .skewDiag .skewDiag) 6 6 9` | 138 | Generic instance matches |

Each named definition has type `Tensor3 Int` followed by the last three dimensions in the table. The four existing definitions are direct terms. The nearby `ss2`, `sw2`, `ww2` at 105,120,121 are size two. There is no named rank theorem for any of the three absent size-three products in scope. No sign, packing, transposition or mode mismatch was found. In particular `wt3` transposes the right input while `ww3` does not. This comparison does not certify any downstream permutation, compression, target selection or encoder.

### Peel costs, exact statements and other witnesses

There is no Lean declaration named `peel_cost` in scope. `Reductions.lean:519–531` zeros a coordinate without shrinking its type. Lines 731–737 give `corner_peeling_lower_bound` under corner and inverse hypotheses, taking `HasRank K T r` to `r0 ≤ r ∧ HasRank K (restrictXZero T x) (r - r0)`. The six `rankGE_of_corner_peel_m` variants in order `01,02,10,12,20,21` start at 775,788,807,826,845,864. Their hypotheses are the vanishing of the selected second-mode fibers away from the first-mode pivot, a right inverse on the selected square block, and rank at least `k` after zeroing that pivot. Their conclusion is `RankGE K T (r0 + k)`. `StructuredTensors.lean` has `checkPeelM` at 207,239,266,293,320,347 and `rankGE_peel_int_m` at 214,246,273,300,327,354 in that order. These replace the first two hypotheses by `checkPeelMij T pivot rows cols N = true` for the corresponding mode order and apply `liftInt K` to the restricted and full tensors.

The following table instantiates the exact common source signature in `Certificates.lean`. Substitute the theorem name, `core`, `full` and numeral `c` from each row. `Xj` and `Yj` abbreviate the actual `restrictXZero` and `restrictYZero` calls at `⟨j, by decide⟩`, applied left to right.

~~~lean
theorem NAME {K : Type} [CField K] {r : Nat}
    (hCore : RankGE K (liftInt K core) r) :
    RankGE K (liftInt K full) (c + r)
~~~

| Definition line and `core` | `full` and operations | Theorem lines and `NAME` | `c` | Integer bridges |
|---|---|---|---:|---|
| 145 `st3_p1` | `st3` Y5 | 147–154 `st3_peel_to_st3_p1` | 1 | m10 |
| 156 `st3_core` | `st3` Y5 X0 | 158–166 `st3_peel_to_st3_core` | 2 | m10, m01 |
| 168 `wt3_p1` | `wt3` Y5 | 170–177 `wt3_peel_to_wt3_p1` | 1 | m10 |
| 179 `wt3_core` | `wt3` Y5 X0 | 181–189 `wt3_peel_to_wt3_core` | 2 | m10, m01 |
| 191 `kt4_d2_f2` | `kt4` X0 X2 | 193–201 `kt4_peel_to_kt4_d2_f2` | 2 | m01, m02 |
| 203 `kt4_d2_f3` | `kt4` X0 X3 | 205–213 `kt4_peel_to_kt4_d2_f3` | 2 | m01, m02 |

All six use `omega` for arithmetic, `decide` for bounds and integer checks, and end in `hCore`. The two `kt4` suffixes identify different restrictions. Both implications quantify over all `CField` instances. The resulting types remain `Tensor3 Int 6 6 6` and `Tensor3 Int 6 6 10` respectively. Identifying a smaller dense core needs its own transfer proof. For completeness the other named peel implications of this form are `uk3_peel_to_uk3_core` (110 definition, 112–119, cost 2), `us3_peel_to_us3_core` (121,123–131, cost 4) and `uw3_peel_to_uw3_core` (133,135–143, cost 4).

Further exact signatures from `Certificates.lean` follow in order at 905–906, 922–923, 939–940, 1010–1012 and 1014–1015.

~~~lean
theorem st3_f3_hasRank_10 : HasRank F3 (mapTensor intToF3 st3) 10
theorem kt4_d2_f2_hasRank_10 : HasRank F2 (mapTensor intToF2 kt4_d2_f2) 10
theorem kt4_d2_f3_hasRank_10 : HasRank F3 (mapTensor intToF3 kt4_d2_f3) 10
theorem st3_charNe2_hasRank_10 {K : Type} [CField K]
    (h2 : (intToRing K).toFun 2 ≠ CRing.zero) : HasRank K (liftInt K st3) 10
theorem st3_Q_hasRank_10 : HasRank Q (mapTensor intToQ st3) 10
~~~

The private `List SparseTerm` definitions `st3_f3_r10_terms`, `kt4_d2_f2_r10_terms`, `kt4_d2_f3_r10_terms` and `st3_Q_r10_terms` start at 891,908,925,996. The first four proofs check them by `decide`, the fourth with scale 2. The rational corollary rewrites and uses `omega` for positivity. No analogous `wt3` witness or unconditional exact-rank closure for `st3`, `wt3` or `kt4` appears here. A length-ten upper witness on a restricted tensor cannot discharge `hCore`.

### Short Lean 4.36.0 route to the ternary exclusion

**Proposed, uncompiled.** Target `RankGE F3 (mapTensor intToF3 ss3) 13` and the same for `sw3`. Use a systematic generator for the projective-plane argument. This avoids building quotient spaces, a projective geometry library, the general-field classification and an explicit parity-check existence theorem.

1. Add the two missing definitions above. Use `Algebra.lean:551–559` (`hasRank_mono`) to pad to exactly 12. Express each contraction as a sum over term slots with coefficients `dotFin x t.w`. Either prove the output version by list induction or use `Reductions.lean:245,272` (`swap02`, `hasRank_swap02`) and `ContractionSoundness.lean:349,950–976,1080–1090`. The swap transposes the slice, harmless if used consistently.
2. Prove a single finite slice contract per tensor. For every nonzero ternary nine-vector give a rank-three lower witness, and either a rank-four lower witness or membership up to sign in a short list. For distinct projective entries of the short list give a rank-five lower witness for **one** of $[C_X\ C_Y]$ and $[C_X^t\ C_Y^t]$. These tests suffice because three active slots preclude rank four, and two words with support union of size four give both stacks as sums of at most four outer products, concatenating the two scaled right vectors or the two scaled left vectors per slot. This replaces intersection calculations in Lean.
3. For reflection enumerate by first nonzero coordinate equal to one, proving normalization and coverage, or split all $3^9-1=19682$ nonzero vectors by prefix. There are 9,841 projective directions. Generate the short lists from $13^2=169$ normalized pairs and add $I$ for `sw3`. The pair checks then involve 14,196 and 14,365 unordered pairs respectively. Check explicit selected square minors and right inverses with `StructuredTensors.lean:143–150,1143–1154` and `Reductions.lean:126–129` on restricted term lists. Alternatively use `HasRankWitness` (`ContractionSoundness.lean:55–59`) with selector matrices. Prove a checker returning success implies a witness, then split closed `by decide` checks into batches. Cache sparse slice formulas with a one-time entrywise equality to `TP_spec`. No trust in unchecked tables, no assumption that one giant reduction fits. These are predicted counts, not measured runtimes.
4. Starting with the nine coordinate parameters, pivot the nine independent words $z(x)$ against the twelve slots. Maintain the corresponding parameter combinations throughout. At each step choose a nonzero remaining word and a nonzero slot outside previous pivots, scale, and clear that slot in every other row. Invertibility of the row operations preserves independence, initially from minimum slice rank. The result is nine words $(e_i,t_i)$ with three common tail coordinates. This is the systematic version of check columns $[-T^t\mid I_3]$ for generator $[I_9\mid T]$. A general inverse witness $UPV=I$ alone does not supply selected pivot columns.
5. Every tail has weight at least two. Proportional tails yield a weight-two difference after scaling. Thus full-support tails give at most four directions $(1,\pm1,\pm1)$. Two weight-two tails missing the same coordinate would give independent three-slot words with union of size four, excluded by the stack witnesses. Hence at most three such tails. Nine rows cannot fit in seven classes. Encode the seven labels directly and use a finite pigeonhole lemma on the list. This is the no-full-line obstruction just on the three coordinate lines.

**Planning estimate for both targets together** is 800–1,400 handwritten Lean lines, excluding generated witness data and batch invocations. Allow roughly 100–180 for definitions, padding and contraction, 200–350 for pivoting and counting, 200–350 for stack and minor soundness, and 300–520 for enumeration, reflection and closure. Kernel reduction cost is the main unmeasured risk. The source already supplies the padding and square inverse bound. The proposal requires new proofs and finite checks.

**Effect on `ss3_f3_r11_m0`.** Mathematically the bound 13 subsumes a length-11 exclusion, which alone yields 12. Once checked for the same tensor, `RankGE ... 13` immediately rules out both 11 and 12 and supplies the predecessor for a length-13 minimality argument on that tensor. At present this is a paper proof and implementation plan. It supplies no Lean theorem for those absent names today, no statement about a SAT run's status, and no length-13 exclusion. Transfer to any separately encoded core or normalized search still requires the appropriate equality or rank-preservation and coverage proofs.
