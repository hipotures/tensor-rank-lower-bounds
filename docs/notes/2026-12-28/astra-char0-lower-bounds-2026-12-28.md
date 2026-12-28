# Three structured products over characteristic zero and odd fields

28 December 2026 · Independent mathematical audit

## Results and scope

Write $D=\mathbb Z[1/2]$. Here rank counts pure tensors with coefficients in the indicated ring. Over a field the same number is the minimum number of rank-one matrices whose span contains a specified slice space. Border rank uses Zariski closure over $\mathbb C$.

| Tensor | Ordinary rank over each of $\mathbb Q,\mathbb C,\mathbb F_3,D$ | Complex border rank established here |
|---|---:|---:|
| kg3 | 14 | 14 |
| ss3 | 13–14 | 9–14 |
| sw3 | 13–14 | 9–14 |

The border intervals for the last two rows record only the elementary bounds used here. The ordinary lower bound 13 below is a separate argument by contradiction involving actual decompositions. It has no claimed extension to limits. In fact all three ordinary field conclusions hold in every characteristic other than two. The proof of 13 is a mathematical argument for review, with no machine verification claimed.

I used the coefficient definitions in `code/structured_tensors.py` (packing, entry policy, multiplication loop) and `formal/StructuredMM/LowerBounds/StructuredTensors.lean` (pk, ent, coef, TP_spec, ofSpec and the three tensor declarations). The kg3 scaled list is in `formal/StructuredMM/LowerBounds/Certificates.lean` under kg3_Q_r14_terms. The same source already names kg3_charNe2_rank_ge_14, kg3_Q_exact_rank_14 and kg3_f3_exact_rank_14. This matters for attribution and project planning. The proof below derives the obstruction independently. I did not compile Lean, run a solver, execute the tensor code or check proof logs. The binary results are premises supplied in the question.

### Coordinates and upper bounds

Use indices 1 through 3 in the mathematics. Packed symmetric coordinates run in order $11,12,13,22,23,33$, skew coordinates in order $12,13,23$, general inputs and all outputs in row-major order. Write
\[
 K(a)=\begin{pmatrix}0&a_1&a_2\\-a_1&0&a_3\\-a_2&-a_3&0\end{pmatrix},
\quad S(a)=\begin{pmatrix}a_1&a_2&a_3\\a_2&a_4&a_5\\a_3&a_5&a_6\end{pmatrix},
\quad W(b)=\begin{pmatrix}b_1&b_2&b_3\\-b_2&b_4&b_5\\-b_3&-b_5&b_6\end{pmatrix}.
\]
The three maps are $K(a)G$, $S(a)S(b)$ and $S(a)W(b)$. In particular the skewDiag input retains a free diagonal. In zero-based Lean indexing the output index is $3i+k$ and the coefficient sums the product of the two entry coefficients at $(i,j),(j,k)$ over $j=0,1,2$.

The following exact text schemes are present under `work/ref/flip-cpd/data/schemes_paper/`. The right column lists every product number whose first input uses a genuine half. The second inputs and output recombinations are integral throughout.

| File | Products with halves |
|---|---|
| kg-333-rank14-rec-0-0-0-q.txt | 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13 |
| ss-333-rank14-rec-0-2-0-q.txt | 1, 4, 7, 11, 12, 14 |
| sw-333-rank14-rec-0-2-1-q.txt | 1, 4, 6, 8, 9, 10, 11, 12 |

For clarity, an exact way to reproduce the upper-bound check from each file is to double the first coefficient row of each product, obtaining a $14\times d_0$ integer matrix $U$, take the second rows as $V$ of size $14\times d_1$, and take the nine output expressions as $P$ of size $9\times14$. For every column $j$ of $U$, compare $P\operatorname{diag}(U_{:j})V$ with twice the coefficient matrix of the map $b\mapsto A(e_j)B(b)$ above. There are 243, 324 and 324 scalar comparisons respectively. For example kg3 gives $c_9=-m_7-m_{10}+m_{12}=-a_2b_3-a_3b_6$. The ss3 formula gives $c_9=m_5-m_9-m_{13}=a_3b_3+a_5b_5+a_6b_6$, and the sw3 formula gives $c_1=m_4+m_6-m_8+m_{10}=a_1b_1-a_2b_2-a_3b_3$. I use the supplied verification of the full witnesses for the upper bounds. These examples and the denominator audit are direct inspections, not a fresh exhaustive replay.

In Lean the kg3 list represents **twice** the tensor, with scalar 2 on terms 4 and 14 and 1 on the other twelve. The sparse checker compares the sum entrywise to $2T$. Thus the only denominator prime is 2, with exponent one. For example the first pure tensor has a half-integral entry from $a_1,b_1,c_2$. Moving scalars between its factors cannot change that entry. Reducing the cleared identity modulo two gives a relation summing to zero. A unital map from $D$ to a field exists precisely when 2 stays invertible. The supplied binary obstruction also precludes any alternative 14-term formula integral at 2 for these targets.

## 1. kg3 is closed by a full exterior flattening

### The net, pencils and symmetries

Set $x=(-a_3,a_2,-a_1)$, so $K(a)y=x\times y=[x]_\times y$. Group the nine coordinates by columns and write $V=F^3$ and $H=F^3$ for the column multiplicity space. The net is
\[
 \mathcal M=\{[x]_\times\otimes I_H:x\in V\}.
\]
Every nonzero member has rank 6. Its kernel is $Fx\otimes H$ and its image is $x^\perp\otimes H$, also for isotropic $x$ over $\mathbb C$. Over the polynomial ring in the three coordinates each block's right syzygies are exactly polynomial multiples of $x$. Indeed the equations $x_i y_j=x_j y_i$ imply $x_i\mid y_i$ by coprimality and the three quotients agree. Skew transposition gives the same left generators. Thus both modules are free with three generators of degree one. There is no invertible slice to normalize in the usual commutator test.

Any independent pair of parameters can be moved to $x=(s,t,0)$. Each block splits by row and column permutations and signs into $L_1=[s\ t]$ and $L_1^t$. Thus there are three minimal indices 1 on each side and no regular part. The pencil has ordinary rank 12. The six blocks give the upper bound. In a length-$r$ expression $U\operatorname{diag}(\ell_i(s,t))V^t$ discard zero terms. Both constant matrices have rank 9 by concision on the two large modes. Over $F(s,t)$ the diagonal is invertible, so $6\ge18-r$. This also explains precisely what one-step ordinary substitution sees. Kill a nonzero first factor by restricting to its annihilating plane. The residual pencil costs 12, giving 13, and all planes give the same cost. Restricting to a line after killing two independent terms gives only $2+6$. On a large mode the contraction at a nonzero general matrix $G$ has rank 2 for $\operatorname{rank}G=1$ and 3 otherwise, since the kernel consists of $x$ parallel to every nonzero column. Transposition gives the other large mode. The elementary last-slice bound there is $8+2$.

The three ordinary flattening ranks are $3,9,9$ by injectivity of the parameter map and the absence of common left or right kernels. The slice rank in the sense of sums of slices is 3. Indeed a cover with at most two slices would leave some nonzero first-mode contraction annihilating every first-mode slice in the cover, expressible by at most two matrices of rank one, contrary to rank 6.

The identity
\[
 [gx]_\times=\det(g)\,g^{-t}[x]_\times g^{-1}
\]
gives the action on the parameter, input and output by $g,\ g\otimes h,\ \det(g)g^{-t}\otimes h$. It is transitive over $\mathbb Q$ on nonzero parameters and on planes, and the large input orbits are indexed by matrix rank. For the mode-preserving stabilizer in these map conventions this accounts for everything. After removing the induced parameter action, the input operator preserves every $Fx\otimes H$ by the kernel formula. The three coordinate lines force block diagonality, and their pairwise sums force equal blocks. The output operator is then determined on the spanning images. Interchanging the two large tensor factors gives a further symmetry up to sign.

### A 27-dimensional inverse

Let $A$ be the three-dimensional space of first linear forms, with basis corresponding to $x_i$. For a tensor with matrices $M_i$ use the Koszul map
\[
 \Phi_T:A\otimes F^9\longrightarrow\Lambda^2 A\otimes F^9,\qquad
 z\otimes y\longmapsto\sum_i(e_i\wedge z)\otimes M_i y .
\]
This exterior (Young) flattening takes a pure tensor to a map of rank at most 2, since wedging by a fixed nonzero vector has that rank and the other matrix has rank at most one. Under the oriented identification $\Lambda^2 A\simeq F^3$ it is three copies of
\[
 X\longmapsto \sum_i [e_i]_\times X [e_i]_\times^t
 =\operatorname{tr}(X)I-X^t=:L(X).
\]
The equality follows by contracting the two alternating symbols, giving $\delta_{ab}\delta_{jk}-\delta_{ak}\delta_{jb}$ on the coefficient of $X_{jk}$ in entry $ab$. On the diagonal this is the all-ones matrix minus the identity, of determinant 2. On each off-diagonal pair it is negative interchange. Hence $\det L=-2$ and $\det\Phi_T=\pm8$ with the sign depending on ordering. More directly,
\[
 L^{-1}(Y)=\tfrac12\operatorname{tr}(Y)I-Y^t .
\]
No division by 3 occurs. In characteristic two the scalar identity is a kernel vector in each block and the rank drops to 24.

Every sum of thirteen pure tensors has flattening rank at most 26. The determinant vanishes on that set and on its complex closure. Thus
\[
 14\le\underline R_{\mathbb C}(T)\le R_{\mathbb C}(T)
 \le R_{\mathbb Q}(T)\le R_D(T)\le14.
\]
The same inverse and upper formula give ordinary rank 14 over every odd field. The seven paired first directions in the witness are $(1,2),(3,9),(4,14),(5,11),(6,8),(7,12),(10,13)$ in product numbering. An actual merger would violate the determinant obstruction. Even approaching 13 by a degeneration is excluded.

## 2. ss3 and sw3

### Flattenings, pencils and the output determinant

Work over a field of characteristic different from two. Write $\mathcal S$ for symmetric matrices and $\mathcal B$ for either $\mathcal S$ or the skewDiag space $\mathcal W$. Both inputs contain the identity. Products span all matrices since left multiplication by $E_{ii}$ selects an arbitrary row of $B$. Thus the $6\times54,6\times54,9\times36$ flattenings have ranks **6, 6, 9**.

For fixed $B$ of rank $r$ the map $S\mapsto SB$ has rank $6-\binom{4-r}{2}$, since symmetric forms vanishing on the image of $B$ descend to the quotient. For fixed $S$ the ss3 formula is the same. In sw3 the ranks at $S$ of ranks 1 and 3 are 3 and 6. Indeed $B\mapsto Bv$ is onto for every nonzero $v$ for either input space, also with $B^t$ in place of $B$. For $\mathcal W$ use the skew matrices to cover $v^\perp$ and a diagonal coordinate with $v_i^2\ne0$ to leave it. For $\mathcal S$ prescribe the value of a symmetric form against a fixed vector in a basis starting with that vector. At rank-two $S$ with kernel $Fu$ the sw3 rank is 5 if $u$ has support of size at most two and 6 otherwise. Indeed $u w^t\in\mathcal W$ requires $u_i w_j=-u_j w_i$ for distinct indices. Nonzero solutions have identical supports, with opposite ratios on each pair, impossible on three indices. In particular either factor line of such a rank-one matrix uniquely determines the other. The same uniqueness holds for $\mathcal S$ by symmetry.

A diagonal input pencil with entries $s,t,s+t$ splits into three one-by-one regular blocks and three columns $L_1^t$, one per off-diagonal variable (sign changes allowed). Its tensor rank is 9 by the output span and the displayed splitting. The pencil $s,t,0$ has rank 6 by the same count, with two active diagonal blocks, one two-entry column and two single-entry columns. Killing four independent factors on an input thus gives a universal pencil estimate of at most $4+6$ by the minimum-over-pencils method. Killing five gives $5+3$. These are limitations of those estimates.

Pair the output with $X$ by the entrywise pairing and put
\[
 C_X(S,B)=\operatorname{tr}(X^tSB).
\]
Its right kernel is $\{B:BX^t\text{ is skew}\}$. On the diagonal output pencil $X=\operatorname{diag}(x_1,x_2,x_3)$, where the $x_i$ are binary linear forms, the six diagonal entries of the slice in suitable order are the three $x_i$ and the three $x_j+x_i$ for ss3 or $x_j-x_i$ for sw3, $i<j$. These linear blocks give the complete pencil there, including zero blocks when present. For $(s,t,s+t)$ in ss3 the factors $2s+t$ and $s+2t$ become associates modulo 3. In sw3 the last three are $t-s,t,s$. In particular $C_I$ has rank 6 for ss3 and 3 for sw3.

Here is a determinant formula that also controls arbitrary output pencils by substitution. Let $\mathcal N=\mathcal B^\perp$ for the entrywise pairing. It consists of skew matrices for ss3 and symmetric zero-diagonal matrices for sw3. Up to a nonzero constant,
\[
 \det C_X=\det X\cdot g(X),\qquad
 g(X)=\det\big(\mathcal N\longrightarrow\mathrm{Skew}_3,\ 
 D'\longmapsto X^tD'-(D')^tX\big).
 \tag{1}
\]
Indeed on all nine matrices take $S\mapsto(S-S^t,\,SX\bmod\mathcal N)$. Its determinant agrees with $\det C_X$ up to fixed basis factors by first taking the kernel of the skew projection. Change variables to $Y=SX$, contributing $(\det X)^3$. On $Y\in\mathcal N$ the first component is $X^{-t}(X^tY-Y^tX)X^{-1}$. Congruence on alternating forms contributes $(\det X)^{-2}$ by the exterior square. This proves (1) for generic $X$ and hence polynomially. The diagonal calculation shows that neither cubic is identically zero, even over characteristic three as a polynomial. In ss3 the second cubic is proportional to $\det(\operatorname{tr}(X)I-X)$, by the alternating-symbol identification. No assumption that a nonzero polynomial has a nonzero value in the base field will be needed.

### Minimum rank and its equality cases

Write $H_u=\{S\mapsto p^tSu:p\in F^3\}$ and $J_v=\{B\mapsto q^tBv:q\in F^3\}$. For $X=uv^t\ne0$ the two spaces are exactly the column and row spaces of $C_X$, of dimension 3 by surjectivity. For independent $u,u'$ the spaces $H_u,H_{u'}$ intersect in the single line generated by $S\mapsto u^tSu'$. One can identify $H_u$ with the quadratics divisible by the linear form $u$ by evaluating on $S=zz^t$. For independent $v,v'$ the spaces $J_v,J_{v'}$ intersect in dimension at most one. The joint evaluation $B\mapsto(Bv,Bv')$ has kernel of dimension at most one by the rank-one uniqueness above, since all its matrices have rows on a fixed line.

If $\operatorname{rank}X=2$, the kernel of $B\mapsto BX^t$ on $\mathcal B$ likewise has dimension at most one. Skew products $BX^t$ kill $\ker X^t$, leaving at most one skew dimension, so $\operatorname{rank}C_X\ge4$. For invertible $X$ the kernel has dimension at most three. Equality requires every skew $K$ to satisfy $KX^{-t}\in\mathcal B$. For ss3, symmetry would give $KM+M^tK=0$ for all skew $K$, $M=X^{-t}$. The induced map on alternating forms is represented by $\operatorname{tr}(M)I-M$ up to transpose, so this forces $M=0$ in odd characteristic (take traces). For sw3 the zero diagonal of $KX^{-t}$ for all $K$ first forces $X^{-t}$ diagonal, and off-diagonal skew symmetry then forces a scalar. Conversely $C_I$ for sw3 has both spaces equal to the respective diagonal coordinate spaces. Each meets $H_u$ or $J_v$ in dimension at most one, by divisibility for $H_u$ or the condition $q\parallel v$ for $J_v$.

Consequently the minimum nonzero output rank is 3. Its projective locus is the Segre of rank-one $X$, plus **one isolated scalar point** for sw3. This distinguishes the tensors under mode-preserving equivalence over either field (and input interchange preserves the distinction). Two independent rank-three slices cannot have **both** their column and row spaces intersecting in dimensions at least two. Ordinary substitution on eight output coordinates gives $8+3=11$. For a pencil in that mode the cost is at least 5, since a length-four cover of two independent slices of minimum rank 3 would force their common supporting spaces to be small. More precisely, in a length-four pencil every term direction has an annihilator giving rank at most 3. Repeated directions give rank at most 2. Two distinct annihilators therefore give rank-three triples sharing two terms, independent on each side inside each triple, a contradiction. This yields $7+5=12$.

### A stronger ordinary lower bound by basis exchange

**Claim.** Neither tensor has a length-12 decomposition, even after extending to an algebraically closed field of characteristic different from two.

We can work over that infinite field throughout. Suppose there is a length at most 12. The pencil argument forces length exactly 12. Write
\[
 C_X=\sum_{\nu=1}^{12} z_\nu(X)a_\nu b_\nu^t
\]
in bases of the two dual input spaces. The coefficient vectors $z(X)$ form a nine-dimensional linear code by output concision. Take a $3\times12$ matrix with this code as kernel and denote its columns by $P_\nu$. Every nonzero codeword has weight at least 3. Hence these columns give distinct points in the projective plane. No four are collinear. Otherwise two different triples on that line give independent rank-three slices sharing two terms, as in the pencil argument. This alone excludes length 12 over $\mathbb F_3$ directly, since deleting just one of the 13 plane points leaves intact lines of four points.

**Step 1. Every simultaneous basis has a forced pattern.** Call a six-index set $E$ a simultaneous basis if both its $a$'s and its $b$'s are bases. Such a set exists by expanding the nonzero determinant (1) by Cauchy–Binet. The subspace $D_E$ of matrices $X$ with code supported inside $E$ has dimension three, since any four columns of the check matrix span three dimensions. In the two bases indexed by $E$, its slices are diagonal with entries $\ell_i=z_i|_{D_E}$ for $i\in E$. Any two entries can be prescribed by solving with the other four check columns. Thus the six forms are nonzero and pairwise nonproportional.

By unique factorization in (1), the determinant of $X$ restricted to $D_E$ is a constant times three distinct entries, called the first three, and $g$ takes the remaining three. At the projective intersection of any two first lines, $C_X$ has rank at most four. If $X$ has rank two, $\det X$ has nonzero differential in the ambient space, whereas $\det C_X$ has zero differential. Thus $g(X)=0$. If $X$ has rank one, the slice has rank three, so at least three entries vanish. In this latter case if $g(X)\ne0$ then all three first entries vanish. This is impossible because the ambient determinant of a rank-one $3\times3$ matrix has order exactly two, while $\det C_X$ has order at least three there. Hence in either case one remaining entry vanishes. At most three entries can vanish by minimum weight. We conclude that precisely two first entries and one remaining entry vanish, the slice has rank three, and $X$ has rank one by singularity and the classification above.

The three vertices are distinct, since concurrence would give four vanishing entries. They use distinct remaining lines, since a line through two vertices would coincide with a first line. Label the first indices $d_1,d_2,d_3$ and the others $e_{12},e_{13},e_{23}$ so that the three rank-one matrices $X_i=u_i v_i^t$ have supports
\[
 T_i=\{d_i,e_{ij},e_{ik}\},\qquad \{i,j,k\}=\{1,2,3\},\quad e_{ji}=e_{ij}.
 \tag{2}
\]
They span $D_E$ since their first coordinates separate them. Both triples of vectors $u_i$ and $v_i$ are bases because $\det X$ is nonzero somewhere on $D_E$. There are **no other** projective rank-one matrices on $D_E$, as is immediate in those two vector bases. In particular an extra triple from the sw3 scalar point cannot count as a fourth rank-one matrix.

**Step 2. Identify the left factors.** All vector equalities of directions below allow independent nonzero scalings. For the triple $T_i$ the left and right terms are bases of $H_{u_i}$ and $J_{v_i}$. Write their forms as $p^t S u_i$ and $q^t B v_i$. The two vector bases $p,q$ are dual up to scalings, since $C_{X_i}=(Su_i)^t(Bv_i)$ and the two evaluations are onto. In particular vectors at unequal positions pair to zero, and matching positions pair nontrivially.

At the shared position $e_{ij}$ the left vector for $T_i$ is $u_j$ by intersecting the two $H$'s. Write $q_{ij}$ for the right vector at that position for $T_i$. After scaling,
\[
 q_{ij}v_i^t-q_{ji}v_j^t\in\mathcal N.
\]
This matrix is nonzero by independence of $v_i,v_j$ and has rank at most two. Neither a skew matrix nor a symmetric zero-diagonal matrix can have rank one here (a nonzero off-diagonal entry gives an invertible principal two-by-two block). Its row and column spaces agree, so
\[
 \langle q_{ij},q_{ji}\rangle=\langle v_i,v_j\rangle .
\]
Both $q$'s annihilate $u_k$ by duality at the other shared position. Thus the $v$'s are dual to the $u$'s up to scaling, and we may normalize $v_i^tu_j=\delta_{ij}$, rescaling the vertex representatives.

Let $B_i$ be the element of $\mathcal B$ dual to the basis functional $b_{d_i}$, vanishing on the five other basis functionals. It kills $v_j,v_k$ by (2), hence $B_i=h_i u_i^t$ with $h_i\ne0$. At position $d_i$ the left vector is proportional to $h_i$, since both $q_{ij}$ and $q_{ik}$ annihilate $B_i v_i=h_i$. Moreover $v_i^th_i\ne0$. Otherwise $q_{ij}\in\langle v_i,v_j\rangle$ has nonzero $v_j$ coefficient by its pairing with $u_j$, so $q_{ij}^th_i=0$ forces $v_j^th_i=0$, and likewise for $k$. The three $h_i$ have distinct directions by rank-one uniqueness in $\mathcal B$, and $h_i$ cannot be proportional to $u_j$ for $j\ne i$.

In the quadratic description of the left dual basis, writing a vector for its linear form, the factors are therefore
\[
 a_{d_i}\ \sim\ u_i h_i,\qquad a_{e_{ij}}\ \sim\ u_i u_j .
 \tag{3}
\]
The only pairs with a common linear divisor are pairs contained together in some $T_i$. This follows by unique factorization, including the possibility $h_i\sim u_i$.

**Step 3. No simultaneous basis differs from $E$ by a single exchange.** Suppose $E'$ replaces one index by a new index. Its three triples from Step 1 are triples of rank-one *parameters*. Any such triple avoiding the new index was already one of (2) by the description of $D_E$. Each new triple involving the new index would contain two old indices whose left quadratics have a common divisor, since they belong to the same $H_u$. By (3) those two already occur in an old triple. The two check points determine a line and the old third point and new point would give four collinear points. Thus no new triple can occur. The three old triples together use all six indices, which proves the assertion.

**Step 4. A contradiction off the diagonal.** Use the two bases indexed by $E$ as coordinates. Every outside term $a_\nu b_\nu^t$ has zero diagonal, since a nonzero diagonal entry at position $i$ would permit a simultaneous exchange at $i$ by the elementary basis replacement criterion. Let $O$ erase the diagonal. The nine-dimensional slice space contains the three-dimensional diagonal subspace from $D_E$. Its image under $O$ has dimension at least three since the full diagonal space has dimension six. In fact it has dimension **six**. To see this, the six outside matrices are linearly independent modulo the diagonal space, since they have zero diagonal and the twelve original matrices are linearly independent (a dependence would remove a term and contradict the bound 12). The six outside coordinates of $z(X)$ can also be prescribed freely by solving the check equations on $E$. Hence the image under $O$ contains each of those six nonzero rank-one matrices.

Choose $X$ for which $O(C_X)=a b^t\ne0$ has rank one. Write $X=\sum x_{ij}u_i v_j^t$ and subtract the diagonal part in these vector bases. This leaves $O(C_X)$ unchanged by (2), so take $x_{ii}=0$. The input $S_i$ dual to the private position $d_i$ kills $u_j,u_k$ and is proportional to $v_i v_i^t$. Recall $B_i=h_i u_i^t$. The private diagonal entry $C_X(S_i,B_i)$ is proportional to $(v_i^th_i)x_{ii}$ and hence zero. The entire private row is zero exactly when $v_i^tX=0$, since $B\mapsto B^tv_i$ is onto. The entire private column is zero exactly when $Xu_i=0$, since $S\mapsto Sh_i$ is onto. These are precisely the zero rows and columns of $(x_{ij})$ at index $i$.

Thus the nonzero row indices and nonzero column indices of $(x_{ij})$ are disjoint, since $a_{d_i}^\mathrm{coord} b_{d_i}^\mathrm{coord}=0$ for the coordinates of the rank-one off-diagonal matrix. Both sets are nonempty. On three indices one set must be a singleton, whence $X$ has rank one and $C_X$ has rank three. Now $C_X$ is $ab^t$ plus diagonal terms only at shared positions. Its rank is one plus the number of these nonzero terms, since both $a$ and $b$ have a nonzero private coordinate and are therefore independent of the shared coordinate vectors. Exactly two shared positions occur. They have a common index $i$, say $e_{ij},e_{ik}$.

Writing $X=uv^t$, the column space $H_u$ contains both those shared basis vectors, as does $H_{u_i}$. Likewise $J_v$ and $J_{v_i}$ contain both corresponding right vectors. The intersection bounds force $u\parallel u_i$ and $v\parallel v_i$. This contradicts $x_{ii}=0$. The proof of the claim is complete.

The proof used actual rank-one covers and the minimum distance of their coordinate codes. Neither survives an arbitrary singular limit in the required form. The exact point where the same strategy loses force for thirteen terms is visible already in Step 1. The check matrix would have four rows. A six-element simultaneous basis can leave only a two-dimensional $D_E$, so two distinct first lines need have no common projective point. The triangle and exchange arguments cannot be asserted in that case.

### Consequences for a ternary proof campaign

For either tensor, reduction gives $R_{\mathbb F_3}\le R_D$ and extension gives $R_{\mathbb C}\le R_{\mathbb Q}\le R_D$. The proof above gives 13 on the field side of both chains. An UNSAT certificate for **length 13** over $\mathbb F_3$ would close $R_D=14$ for that tensor. A length-11 exclusion such as the target named ss3_f3_r11_m0 gives 12, and a length-12 exclusion gives 13. Neither settles the dyadic question. No conclusion about a run's status is needed. A ternary length-13 witness would close the ternary rank at 13 but leave lifting open. Conversely a characteristic-zero exclusion of length 13 would already settle the dyadic and rational questions independently of ternary behavior.

The two tensors have different slice geometry in both characteristics studied, yet the bounds here agree. No rank separation follows. For a finite search at length 13 one necessary condition is a spanning set of 13 distinct points of $\mathbb P^3(\mathbb F_3)$ with no four collinear, by the same check-column argument. There are 40 ambient points. Collinear triples must realize the classified minimum slices. This is a pruning condition only. A direct unnormalized search has $13(6+6+9)=273$ field coordinates and 324 coefficient equations per tensor. A projective normalization or orbit restriction needs its own coverage proof.

## 3. Verification and publication priorities

For **kg3** the following are ranked by expected verification effort. The first is sufficient and has repository theorem names already. The other two give alternative certificate formats.

1. **Replay a scaled inverse and the scaled witness.** Form the $27\times27$ integer matrix $M=\Phi_T$ and the three-block integer map $N$ given blockwise by $Y\mapsto\operatorname{tr}(Y)I-2Y^t$. Verify $MN=2I_{27}$ with the same signed permutations as the chosen exterior bases. There are 729 output entries, at most $27^3=19,683$ scalar products in a dense multiplication, and just two nonzeros per row of $M$ in the block basis. The upper test has $243\cdot14=3,402$ summand contributions. This is tiny exact arithmetic. For publication include the rank-two pure-image proof, the exterior-basis convention, the scaled identity, and the upper list. Cite the existing Lean declarations for ordinary rank separately from the closure argument for border rank. This audit does not certify the build or assert that the latter statement is formalized.
2. **Check a nonzero minor modulo an odd prime.** Reduce this same integer $27\times27$ matrix modulo 3 or 5 and certify full rank by elimination or inverse. A few tens of thousands of small-field operations suffice. A nonzero residue proves the integer determinant is nonzero and the same polynomial obstruction holds over characteristic zero. Only the integer matrix needs reduction. The unknown hypothetical decomposition never has to be reduced. At 2 this test fails.
3. **Export a factored Nullstellensatz certificate if an equation-level artifact is desired.** Use 273 variables, 243 cubics $f_\alpha=U_\alpha-T_\alpha$ with $U=\sum_{i=1}^{13}a_i\otimes b_i\otimes c_i$. Put $B=\Phi_U$, $M=\Phi_T$, $d=\det M$. For column $j$ and tensor coordinate $\alpha$ define
\[
 h_{j\alpha}=\det[B_1,\ldots,B_{j-1},(\Phi_{E_\alpha})_j,M_{j+1},\ldots,M_{27}]
\]
where $E_\alpha$ is the unit tensor. Telescoping replacements and linearity give
\[
 1=-d^{-1}\sum_\alpha f_\alpha\sum_{j=1}^{27}h_{j\alpha}.
\]
Indeed $\det B=0$ identically by the rank bound over the fraction field of the variable ring. Each coordinate enters just two columns with signs, hence at most 486 nonzero determinant calls of order 27, equivalently signed minors of order 26. Multiplier degrees are at most 78. A checker can retain the determinants as circuits and prove the telescoping lemma once. Expanding a dense monomial basis through degree 81 would allow $\binom{354}{81}$ monomials. A general Gröbner search is unnecessary. The certificate works over $\mathbb Z[1/2]$ as $d=\pm8$.

**Why finite-field rank SAT is a different proposition.** For an integral tensor and a fixed prime $p$, reduction from $\mathbb Z_{(p)}$ (fractions with denominator prime to $p$) implies $R_{\mathbb F_p}\le R_{\mathbb Z_{(p)}}$. A given rational decomposition reduces at every prime outside its finite denominator support. No prime works unconditionally for *all* hypothetical rational decompositions by a ring map from $\mathbb Q$. Finitely many finite-field lower bounds alone leave open denominators meeting all tested primes. Clearing a common denominator divisible by $p$ annihilates the target after reduction. Even a dyadic upper witness gives no denominator control on shorter rational formulas. Sufficient extra information would be a proved common restriction ensuring at least one tested prime of good reduction for every candidate, or exclusions at infinitely many distinct primes. The polynomial minor in priority 2 avoids this quantifier problem entirely.

For **ss3 and sw3**, the most useful additional independent check is a formal audit of the dimension-three determinant restriction, the two shared positions in (2), and the exchange and off-diagonal arguments. Their largest slice matrices are $6\times6$ and the check matrix is $3\times12$. The main work is proving the implications uniformly, not enumerating examples. A proof excluding 13 terms remains needed to turn either ordinary interval into 14. Binary certificates, the inspected upper formulas, and the kg3 determinant do not supply that step.

