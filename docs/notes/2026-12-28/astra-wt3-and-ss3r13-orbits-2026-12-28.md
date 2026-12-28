# Weight-three branches for ss3 and sw3, and the rank-ten question for wt3

*28 December 2026 · Independent hand derivation · Projective counts over the ternary field*

## Conclusions and scope

The proposed simultaneous action on `ss3` is exact. Its two projective rank-one orbits have sizes **117 and 52**. For `sw3` the effective group on output parameters has order **24**. There are **17 rank-one orbits and one scalar orbit**. A weight-three branch fixes a dual pair of bases, with 234 possibilities before the point stabilizer acts. The complete terms still have 24 output coefficients to choose. The residual output dimension is exactly eight. In particular the trace-zero symmetric branch always leaves a concise **6 by 6 by 8** problem.

For both signs the peeled tensor has **rank exactly eight** over every field of characteristic different from two. The full lower bound obtained here is ten. I prove a further obstruction over the ternary field. **Every length-ten formula for wt3 would have to cancel products below the diagonal or at position (3,4) of the output pencil.** I give a length-ten formula for st3 that avoids both regions. This distinction and the slice counts favor UNSAT in my judgment, with low confidence. The unrestricted wt3 rank-ten decision remains open in this study.

I used the structured entry and product definitions and the prescribed peel in `crates/frontier-orch/src/tensor.rs`. The paper-scheme filenames for size 333 advertise the following lengths. The suffixes are filename metadata only.

| Operation | q | z |
|---|---:|---:|
| ss | 14 | 15 |
| sw | 14 | 15 |
| st | 10 | 11 |
| wt | 11 | 11 |

I did not inspect scheme arrays, run a search or check any certificate. The premise about the existence of a classified weight-three point is assumed throughout Part I. No conclusion about a SAT implementation depends on knowing its encoding.

## I. Full matrix outputs

Write $V=K^3$, $\mathcal S=\operatorname{Sym}_3(K)$ and $\mathcal W=\operatorname{Diag}_3(K)\oplus\operatorname{Alt}_3(K)$. Use the entrywise pairing $\langle X,Y\rangle=\operatorname{tr}(X^tY)$. The two forms are
$$
 T(S,B,X)=\langle X,SB\rangle,\qquad S\in\mathcal S,\quad
 B\in\mathcal S\text{ or }\mathcal W.
$$
Write a term as $a(S)b(B)\langle X,C\rangle$. In particular $C^t x$ in the weight test denotes the list of evaluations of the output columns after vectorization. I use $C_i$ for the individual output matrices.

### 1. The symmetric pair

For $S'=gSg^t$, $B'=g^{-t}Bg^{-1}$ and $X'=g^{-t}Xg^t$ one has
$$
 S'B'=gSBg^{-1},\qquad (X')^t=gX^tg^{-1},\qquad
 \operatorname{tr}((X')^tS'B')=\operatorname{tr}(X^tSB).
$$
Both input spaces are preserved. This identity has multiplier one and uses precisely the stated parameter convention. On $X=uv^t$ the pair transforms by $(g^{-t}u,gv)$. Each projective matrix determines exactly one ordered pair of projective points. Identify $u$ with a line equation and $v$ with a point of the projective plane. The group is transitive on incident pairs and on nonincident pairs by choosing bases adapted to $\ker u^t$ and $v$. Each of 13 lines contains four of the 13 points. Thus

| Condition | Representative | Size |
|---|---|---:|
| $u^tv\ne0$ | $E_{11}$ | $13\cdot9=117$ |
| $u^tv=0$ | $E_{13}$ | $13\cdot4=52$ |

Input interchange takes $SB$ to $(SB)^t$ and requires $X\mapsto X^t$. It preserves each class.

### 2. The exact mode-preserving group of sw3

Over $K=\mathbb F_3$, every triple of invertible linear maps preserving the trilinear form is of the following form, with $P$ a signed permutation matrix and $\alpha,\beta\in K^\times$.
$$
 (S,B,X)\longmapsto
 (\alpha PSP^t,\ \beta PBP^t,\ (\alpha\beta)^{-1}PXP^t).
$$
Here $P$ and $-P$ give the same map. The linear group has order $4\cdot24=96$, and its effective projective image has order 24. If automorphisms are instead taken up to a multiplier of the whole tensor, the output gets one more independent scalar.

**Proof of completeness.** First, $B\mapsto Bv$ and $B\mapsto B^tv$ are onto for every nonzero $v$. An annihilator of the skew part is proportional to $v$, and the diagonal part kills that possibility. The same surjectivity for symmetric inputs follows by extending a prescribed column in adapted coordinates.

A rank-one $ab^t\in\mathcal W$ satisfies $a_i b_j=-a_j b_i$ for $i\ne j$. The two supports coincide. The ratios $b_i/a_i$ must be opposite on each pair of supported indices. Hence the support has size one or two and for each allowed left line there is just one right line. In particular the space of $B$ with columns in any fixed line has dimension at most one. For a fixed $S$ of rank one the map $B\mapsto SB$ has rank three by surjectivity. For rank two its kernel has dimension at most one, and for rank three the kernel vanishes. Thus an automorphism on the first input must permute the 13 projective squares $[ww^t]$.

Four distinct such squares are dependent exactly when the four points lie on a line. Indeed a noncollinear triple can be put on the coordinate axes and a fourth square cannot be diagonal. The permutation therefore preserves lines. By the fundamental theorem of projective geometry over the prime field it comes from some $g\in\mathrm{GL}_3$. After undoing congruence, a linear map fixing all the square lines is scalar. On each four-point line the dependence is unique with every coefficient nonzero, forcing the four eigenvalues equal. The squares span. Absorb this scalar separately.

Let $L$ be the induced change on product matrices, so $L(SB)=gSg^t\,\psi(B)$ after normalization. Products at $S=ww^t$ span $wV^t$. Thus $g^{-1}L$ preserves each $wV^t$. Applying this first to $e_i$ and then to $e_i+e_j$ shows it is common right multiplication by some $h$. Taking $S=I$ now gives $\psi(B)=g^{-t}Bh$. Put $P=g^{-t}$ and $Q=h^t$ temporarily. Preservation of $P\mathcal W Q^t=\mathcal W$ forces $P$ to permute the nine allowed rank-one left lines. Their complement consists of the four all-nonzero points. These form a projective frame, as one can check by choosing signs with first entry one. Its setwise stabilizer has at most $4!$ elements and already contains the 24 projective signed permutations. Thus $P$ is monomial. Undo its common congruence. The remaining right multiplier must be diagonal by the images of $E_{ii}$ and scalar by those of $E_{ij}-E_{ji}$. Over this field $P^{-t}=P$ for signed permutations. Restoring scalars and taking the inverse adjoint on parameters proves the assertion. Direct substitution verifies sufficiency.

### 3. Complete orbit table for sw3

In the next table a string such as `+-0` means $(1,-1,0)^t$. Each row represents $uv^t$. Put $a=|\operatorname{supp}u|$, $b=|\operatorname{supp}v|$, $k=|\operatorname{supp}u\cap\operatorname{supp}v|$. The fourth invariant $m$ is the smaller multiplicity of the two signs of $u_i v_i$ on the intersection.

| $a,b,k,m$ | $u$ | $v$ | Size |
|---|---|---|---:|
| 1,1,1,0 | `+00` | `+00` | 3 |
| 1,1,0,0 | `+00` | `00+` | 6 |
| 1,2,1,0 | `+00` | `++0` | 12 |
| 1,2,0,0 | `+00` | `0++` | 6 |
| 1,3,1,0 | `+00` | `+++` | 12 |
| 2,1,1,0 | `++0` | `+00` | 12 |
| 2,1,0,0 | `++0` | `00+` | 6 |
| 2,2,1,0 | `++0` | `+0+` | 24 |
| 2,2,2,0 | `++0` | `++0` | 6 |
| 2,2,2,1 | `++0` | `+-0` | 6 |
| 2,3,2,0 | `++0` | `+++` | 12 |
| 2,3,2,1 | `++0` | `+-+` | 12 |
| 3,1,1,0 | `+++` | `+00` | 12 |
| 3,2,2,0 | `+++` | `++0` | 12 |
| 3,2,2,1 | `+++` | `+-0` | 12 |
| 3,3,3,0 | `+++` | `+++` | 4 |
| 3,3,3,1 | `+++` | `++-` | 12 |
| scalar | $I$ | — | 1 |

A permutation aligns the four support regions. Coordinate sign changes normalize $u$ on its support and $v$ off that support. On the common support the residual sign list is taken up to permutation and global reversal. This proves both separation and transitivity. For a check, the number of ordered support choices is
$$
 N=\binom3a\binom ak\binom{3-a}{b-k}.
$$
Multiply by $2^{a+b-2}$ and by the fraction of $k$-bit sign lists of minority size $m$, namely $\binom km(2-\mathbf1_{2m=k})/2^k$. The rank-one totals by $a$ are $39,78,52$. The fixed point $I$ adds one, for **170**. Its trace is zero in this field, but its matrix rank separates it.

### 4. The three active products and their exact freedom

Define $H_u=\{p^tSu:p\in V\}$ and $J_v=\{q^t Bv:q\in V\}$. For **every** row of the table the following substitution specifies all three forms on each side, including signs. For $r=(i,j,k)^t$ set
$$
 D_\epsilon(a,b,c,d,h,f;r)=
 (ia+jb+kc,\ \epsilon ib+jd+kh,\ \epsilon ic+\epsilon jh+kf)^t .
$$
Use $h_u=D_+(a,b,c,d,h,f;u)$ and $j_v=D_-(A,B,C,D,H,F;v)$ for sw3, with the six letters in packed upper order. For ss3 use the plus sign on both sides. Explicitly the two ss3 pairs are
$$
 E_{11}:\ ((a,b,c)^t,(A,B,C)^t),\qquad
 E_{13}:\ ((a,b,c)^t,(C,H,F)^t).
$$
For the scalar sw3 point replace the pair by $((a,d,f)^t,(A,D,F)^t)$ since the skew part cancels in the trace.

In each case $T_X=h_u^t j_v$ with two surjective three-coordinate maps. Normalize the three nonzero evaluations to 1 by absorbing them into input factors. For $G=[g_1\ g_2\ g_3]\in\mathrm{GL}_3$ the exact products are
$$
 (g_i^t h_u)\,(e_i^t G^{-1}j_v)\, C_i,\qquad
 C_i=C_*+Z_i,\quad \langle X,C_*\rangle=1,\quad Z_i\in X^\perp.
$$
One can take $C_*=E_{ij}/X_{ij}$ at any nonzero entry. This list is exhaustive. A sum of three dyads of matrix rank three must use bases of its two intrinsic spaces, and the coefficient identity forces the inverse basis on the right. With column scalings and term order removed there are $26\cdot24\cdot18/(2^3 3!)=234$ choices of $G$. A change of basis inside the slice generally changes the lifted tensor. Setting $G=I$ alone would discard branches.

For a precise stabilizer convention take the lexicographically first sorted triple of projective columns after normalizing first nonzero entries and acting by the following groups. For ss3 use $g^t$ with $g^{-t}u\sim u,gv\sim v$. In coordinates of the triple the marked pair is $(G^{-1}u,G^tv)$, taken modulo simultaneous projective monomials acting contragrediently. Thus the same 17-row table splits into ten nonincident and seven incident types for these two stabilizers, before input swap. Indeed a change between marked pairs in these coordinates lifts back to the stabilizer, and over this field the contragredient of a signed permutation equals itself. For sw3 use $P^t$ with $Pu\sim u,Pv\sim v$ in the table, and for $I$ use ordinary coordinate permutations on the diagonal forms. These prescriptions also work when the stabilizer is trivial. The corresponding parameter change must act on the output lifts too.

### 5. Residual dimensions and the limits of the branch

There are $3\cdot8=24$ free field coordinates in the lifts after choosing the slice basis. Once they are fixed, the remaining ten output columns lie in $X^\perp$. In the original input spaces the ten terms have 200 raw coordinates, or **180** after two nonzero factor normalizations per term on affine charts. They must match $6\cdot6\cdot8=288$ coefficients. These are counts of unknowns and equations, not a dimension calculation for a solution variety. If an input drops to five the corresponding counts are 190, **170** and 240. A length-at-most search can include zero terms separately.

Here is a check of concision that also distinguishes fixing the slice from peeling a whole term. Let $R$ be the residual. If $R_Y=0$, then $T_Y$ lies in $H_u\otimes J_v$. Testing $S=ww^t$ for $w^tu=0$ gives $w^tY=0$ by surjectivity. Hence $Y=ur^t$. Testing all $Bv=0$ gives $Br=0$ for all such $B$. For symmetric $B$ use squares on $v^\perp$, and for sw3 use the skew cross-product matrix of $v$, whose kernel is $Kv$. Thus $Y\in KX$. For the scalar branch take all symmetric off-diagonal basis matrices $S$. The condition $SY\in\mathcal W^\perp$ means symmetric with zero diagonal, forcing all off-diagonal entries of $Y$ zero and its diagonal entries equal. In all branches the output dimension is exactly eight.

For a rank-one parameter the following tests describe **all** additional input losses.

* A left kernel vector $S_0$ must annihilate every $B$ with $Bv=0$ by left multiplication. In the symmetric case the images of the squares span $v^\perp$. In the other case the cross-product matrix already has this image. Hence $S_0\sim vv^t$. It can disappear only if $u^tv\ne0$. For sw3 one also needs $v$ supported on a single coordinate. Indeed, given two supported indices $i,j$, take $K=E_{ij}-E_{ji}$ and a diagonal $D$ such that $Dv=-Kv$. Then $B=D+K$ kills $v$ but $B^tv=-2Kv\ne0$. For the remaining candidates define $D_v=I$ for ss3 and $D_v=2E_{ii}-I$ for sw3 with $v\sim e_i$. Then $B^tv=D_v Bv$. The exact test with $S_0=vv^t$ is $(g_i^t S_0u) C_i=v g_i^t D_v$ for each term $i$, obtained by comparing coefficients of $G^{-1}Bv$.
* A right kernel vector $B_0$ must have image in $Ku$ by testing $Su=0$, hence $B_0=uz^t$. For ss3 take $z=u$. For sw3 use the unique allowed right line from the support rule above, with no candidate for support three. One needs $z^tv\ne0$. The exact test is $(e_i^tG^{-1}B_0v)C_i=(G^{-t}e_i)z^t$ for all $i$.
* The two losses cannot coexist. The first requires the three $C_i$ to span $vV^t$, the second requires $Vz^t$. For $I$ neither loss is possible, since a left kernel vector would kill all skew matrices and a right one would be killed by all symmetric off-diagonal matrices.

Thus E13 always leaves both input dimensions intact. E11 can lose one only on the indicated special lifts. For instance choose $G$ with all entries of its first row nonzero and use the left test to define the lifts. The resulting matrices do have evaluation one. For sw3 the same tests apply independently to each displayed pair. There is a genuine output restriction and a three-term budget reduction **conditional on the lifts**. There is no uniform lossless corner peel or immediate contradiction for either ss3 point. The parameter counts alone give no reliable SAT runtime bound.

## II. The two triangular-output tensors

### 6. Definitions, exact pencils and flattenings

Write $s=-1$ for wt3 and $s=1$ for st3. The packed order is $11,12,13,22,23,33$. The first matrix and the second with corresponding capital letters have shape
$$
 A_s=\begin{pmatrix}a&b&c\\ sb&d&h\\ sc&sh&f\end{pmatrix},\qquad B_s=A_s(A,B,C,D,H,F).
$$
The second input lookup uses **row $k$, column $j$**. Both inputs have the same structure. The output is $\operatorname{upper}(A_s B_s^t)$, explicitly
$$
 (aA+bB+cC,\ saB+bD+cH,\ saC+sbH+cF,\
 bB+dD+hH,\ bC+sdH+hF,\ cC+hH+fF).
$$
Transposing the second input itself is an invertible reparametrization. The displayed signs keep the repository coordinates.

Pair the outputs with $(x,y,z,w,t,u)$ in this order and abbreviate $p=x+w$, $q=x+u$, $l=w+u$. The matrix of this bilinear form, in the two packed bases, is
$$
 M_s=\begin{pmatrix}
 x&sy&sz&0&0&0\\
 0&p&t&y&sz&0\\
 0&0&q&0&y&z\\
 0&0&0&w&st&0\\
 0&0&0&0&l&t\\
 0&0&0&0&0&u
 \end{pmatrix},\qquad \det M_s=xpqwlu .
$$
The pp instructions at modulus three delete second-input index 5 ($F$), then first-input index 0 ($a$), using zero-based indices. The $f$ and $A$ directions vanish. In surviving coordinates $(b,c,d,h)$ and $(B,C,D,H)$ the concise tensor, up to basis choice, has pencil
$$
 N_s=\begin{pmatrix}
 p&t&y&sz\\0&q&0&y\\0&0&w&st\\0&0&0&l
 \end{pmatrix},\qquad p+l=q+2w,\qquad \det N_s=pqwl .
$$
The same deletion defines the comparison core over other fields. For either pencil the determinant on any line is the displayed product with each linear form evaluated on the line. In particular these determinants alone do not distinguish the signs.

The three ordinary flattening ranks are $(6,6,6)$ and $(4,4,6)$. Output independence follows from the entries. For the full tensor there are invertible contractions in both input modes, for example at the identity. More generally the fixed-first-input determinant, up to ordering sign, is
$$
 a(ad-sb^2)\det A_s,
$$
and for fixed second input it is $F(DF-sH^2)\det B_s$. Group outputs by column $k$ for the first formula, using the new variables of row $k$ of $B_s$ in columns $1$ through $k$. The diagonal blocks are leading principal submatrices up to column signs. Group by row in reverse order for the second formula, giving trailing blocks. The minimum nonzero input slice rank is one on each side, attained at $f$ and $A$ respectively. For any singular input the exact rank can also be read as six minus the dimension of structured matrices whose row $k$ is orthogonal to the first $k$ rows of $A_s$, or whose row $i$ is orthogonal to rows $i$ through 3 of $B_s$ when the second input is fixed.

For the core the two input ranks at nonzero vectors are
$$
 \rho_L=\begin{cases}4&b\ne0,\\1+[c\ne0]+[d\ne0]&b=0,\end{cases}
 \qquad
 \rho_R=\begin{cases}4&H\ne0,\\1+[C\ne0]+[D\ne0]&H=0.\end{cases}
$$
For example the four coefficient forms at fixed left input are $bp,bt+cq,by+dw,sbz+cy+sdt+hl$. Independence when $b\ne0$ follows successively from $z,t,y,p$, and the other cases follow directly from the pencil. This also checks input concision.

### 7. Output ranks and a sign-sensitive count

The minimum nonzero output ranks over both $\mathbb Q$ and $\mathbb F_3$ are **three for the full tensor and one for the core**. The assertions hold over all fields considered here. For the full tensor, the six diagonal forms have at least three nonzero entries whenever $(x,w,u)\ne0$. For just one nonzero coordinate they have three, for two at least four, and for three at least four since the three pairwise sums cannot all vanish. When all three coordinates vanish, $yt\ne0$ gives a nonzero four-row minor on rows $1,2,3,5$ and columns $2,3,5,6$. Otherwise any nonzero combination has rank three, using rows $1,2,3$ for $t=0$ or columns $3,5,6$ for $y=0$. For the core rank one occurs precisely on the $z$-axis. The diagonal relation precludes a single nonzero diagonal entry, and the $y^2$ and $st^2$ minors force $y=t=0$ in rank one.

The projective output distributions are as follows.

| Pencil over $\mathbb F_3$ | 1 | 2 | 3 | 4 | 5 | 6 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| $M_+$ | 0 | 0 | 32 | 116 | 189 | 27 | 364 |
| $M_-$ | 0 | 0 | 32 | 92 | 213 | 27 | 364 |
| $N_\pm$ | 1 | 84 | 198 | 81 | 0 | 0 | 364 |

Here is a derivation by pivoting. For $M_s$ use the nonzero diagonal pivots, retaining the Schur complement on the zero indices. Normalize the first nonzero among $x,w,u$ to one whenever possible.

* With all three zero there are five points of rank three and eight of rank four.
* For $x$ alone the remaining block has rank zero if $t=0$ and two otherwise. For $u$ alone use $y=0$. For $w$ alone the two surviving pivots off the diagonal are proportional to $z-yt/w$. Both vanish together, and the remaining cross entry also vanishes then. These cases give 27 points of rank three and 54 of rank five. Equivalently the full rank-three locus is exactly the nonzero rank-one upper triangular parameter matrices with rows $(x,y,z),(0,w,t),(0,0,u)$.
* For exactly two nonzero coordinates with nonzero sum one obtains 81 points of rank five. With $x=-u$ and $w=0$ the two zero indices $3,4$ have no connecting entry, giving 27 of rank four. With $x=-w$ and $u=0$ the reduced entry from index 2 to 6 is
$$
 -(t/x+st/w)(z-yt/w).
$$
Indeed back-substitute from the last coordinate one through rows 5, 4 and 3. This entry vanishes identically for the plus sign. For the minus sign it survives at $2\cdot3\cdot2=12$ of 27 points. The case $w=-u$, $x=0$ gives the same count by transposing, reversing the index order except for keeping 3 and 4 fixed, and conjugating by a sign $s$ at index 3. This exchanges $x,u$ and takes $(y,t)$ to $(st,sy)$. These two sets of twelve account for the entire difference.
* When all three are nonzero and equal there are 27 invertible slices. Otherwise one sign differs. When the exceptional coordinate is $x$ or $u$ the two zero pivots are connected by $t$ or $y$ respectively. For exceptional $w$ the entry is $sz-ty/q-yst/w$. Each case gives nine of rank four and eighteen of rank five.

For $N_s$ count vectors first. With $qw\ne0$ eliminate both middle pivots. The remaining two by two triangular block has diagonal $p,l$ and a free translated $sz$. Of twelve choices of $(q,w,p)$, two give $p=l=0$, four have exactly one zero, and six have neither zero. This yields 18, 144 and 162 vectors of ranks two, three and four. With exactly one middle pivot nonzero the surviving block has first row $(p,\eta,*)$, middle row $(0,0,\theta)$ and last row $(0,0,l)$, where $\eta,\theta$ are independent signed $y,t$ in some order. Its rank is $[(p,\eta)\ne0]+[(\theta,l)\ne0]$ since $p+l\ne0$. This gives 72 and 252 vectors of ranks two and three. With both middle pivots zero, $p=-l$ and every nonzero vector off the $z$-axis has rank two, giving 78 such vectors and two of rank one. Dividing by two gives the table.

### 8. Exact core rank by a one-dimensional extension argument

Use the elementary characterization of tensor rank as the least number of rank-one matrices spanning a space that contains the output pencil. This follows by expanding the slices in those generators, with the expansion coefficients giving the output factors.

**Lower bound.** Write $L=\{N_s\}$. A six-dimensional span is impossible since $L$ has only one rank-one line. If seven generators suffice they span a seven-dimensional space $U$ with $U/L$ a line. Every generator outside $L$ can be scaled to have the same image in that quotient.

Consider entries in rows 2 through 4 of column 1. If this common three-vector is nonzero, every outside generator has lower three rows with column space in that same fixed line, by rank one. The inside generators are multiples of $E_{14}$ and contribute nothing there. This contradicts the independent lower directions of $L$. Hence that vector vanishes. The row version applied to the first three entries of row 4 gives zero too. There must now be a generator with entry 11 nonzero. It is supported in row 1 and lies outside $L$. Thus the common quotient image forces all generators to have zero entries 23 and 32 as well as the other prescribed zeros.

On this remaining nine-entry pattern the three coordinates modulo $L$ are
$$
 (m_{11}-m_{22}-2m_{33}+m_{44},\ m_{12}-s m_{34},\ m_{13}-m_{24}).
$$
The first is nonzero for the row-1 generator just found. Normalize it to one for every outside generator. Such a generator has exactly one nonzero diagonal entry. Indeed two would force a forbidden entry, and the normalization rules out zero. At each of the four possible diagonal positions its value is fixed. With pivot 11 or 44 the generator is confined to the first row or last column. Pivot 22 allows only rows $1,2$ and columns $2,4$, and pivot 33 only rows $1,3$ and columns $3,4$. In each case the other two quotient coordinates determine all remaining entries except possibly 14. Consequently the span has dimension at most $4+1=5$, a contradiction.

**Upper bound.** With $e_i$ the four coordinate vectors, use the four diagonal units, $E_{14}$ and the three dyads below.
$$
 e_1(e_2+e_3)^t,\qquad (e_2+s e_3)e_4^t,\qquad
 (e_1+e_2)(e_2-e_4)^t .
$$
Modulo the first five units these give $E_{12}+E_{13}$, $E_{24}+sE_{34}$ and $E_{12}-E_{24}$. Adding the last two gives the $t$ direction, and subtracting the last from the first gives the $y$ direction. This even supplies an integral upper formula. Hence **$R(N_s)=8$** and a core lower bound of nine is impossible.

**Transfer.** In any formula for $M_s$, set $F=0$. The coefficient of $f$ is then zero. Choose a term originally involving $f$ and substitute for $f$ a linear form in the other variables killing that term. This leaves precisely the restriction, at cost at least one. Now set $a=0$ and analogously eliminate an originally present $A$ in this restricted formula, since before setting $a=0$ its coefficient is $ax$. The result is $N_s$ with at least two terms saved. Thus $R(M_s)\ge10$. This proves the lower bound without a certificate, including over $\mathbb Q$. Specialization to $\mathbb F_3$ gives the same lower bound over $\mathbb Z[1/2]$. An equality on the core supplies no automatic lift.

### 9. An explicit ten-product comparison formula for st3

The following identity is derived directly in pencil coordinates. Put $U=B-H$, $V=D-C$ and define
$$
 m_0=q,\qquad m_1=y+t,\qquad m_2=z+p,\qquad
 \lambda_0=m_0-m_2,\quad \lambda_{\pm1}=(m_2\pm m_1)/2.
$$
The scalar trilinear form for $M_+$ is the sum of
$$
\begin{aligned}
 &xa(A-D)+u(f+a+2c-d)F+w(d-a)(D-F)\\
 &+\sum_{\sigma=\pm1}\frac{y+\sigma p}{2}(a+\sigma b)(U+\sigma V)\\
 &+\sum_{\sigma=\pm1}\frac{l+\sigma t}{2}\big(h-c+\sigma(d-a)\big)(H+\sigma F)\\
 &+\sum_{i=0,\pm1}\lambda_i(i^2a+ib+c)\big(C+iH+(i^2-1)F\big).
\end{aligned}
$$
For verification the two paired sums are $y(aU+bV)+p(aV+bU)$ and $l((h-c)H+(d-a)F)+t((h-c)F+(d-a)H)$. The last sum gives
$$
 m_2 aC+m_1 aH+m_1 bC+m_2 bH+m_0 cC+m_1 cH+(m_2-m_0)cF.
$$
Collecting gives exactly the six outputs of §6 with $s=1$. The product count is $3+2+2+3=10$ over $\mathbb Z[1/2]$. Every individual dyad is upper triangular and zero at position $(3,4)$. Other zero entries such as $aD$ do use cancellation. Together with §8 this proves equality for st3.

### 10. A restricted rank-ten obstruction for wt3 over the ternary field

Assume each individual input dyad is upper triangular and vanishes at position $(3,4)$, the product $cD$. Equivalently each dyad stays upper triangular after simultaneously interchanging indices 3 and 4 as well. This allows cancellations at $aD,aH,aF,bF,dF$. It is an additional hypothesis. The following proof excludes all such formulas of length ten for the minus sign, including those with arbitrary output factors.

**Step 1. Forced counts.** Only a dyad confined to row $a$ can meet column $A$, and only one confined to column $F$ can meet row $f$. After removing row $a$ and column $F$ at least eight dyads must survive by §8. Thus exactly one term meets $A$ and exactly one meets $f$, and they have coefficients proportional to $x,u$ respectively. Subtract these two terms, retaining rows $a,b,c,d,h$ and columns $B,C,D,H,F$. All changes to the pencil are multiples of $x$ on row $a$ and of $u$ on column $F$.

Group the eight remaining rectangles as follows. A rectangle meeting $cC$ belongs to group $Q$ and one meeting $dD$ belongs to group $R$. These are disjoint because $cD,dC$ are forbidden. All others fit into the top two rows $a,b$ (group $P$) or the last two columns $H,F$ (group $L$). Indeed any rectangle reaching both the lower three rows and first three columns meets $cC$ or $dD$. Assign ambiguous rectangles either way. Column $B$ and row $h$ each need two independent coefficient forms, hence $P,L$ each have at least two members. Group $R$ has at least one. On rows $a,b,c$ and columns $B,C$ the five forms $sy+\alpha' x,p,sz+\beta' x,t,q$ are independent. Only $P,Q$ contribute. On rows $c,h$ and columns $C,H,F$ the analogous five forms are $q,y,z+\gamma' u,l,t+\delta u$, from $Q,L$. Thus $|P|+|Q|,|L|+|Q|\ge5$. With eight terms this forces
$$
 (|P|,|L|,|Q|,|R|)=(2,2,3,1).
$$

**Step 2. Two diagonalizable two-by-two maps.** The $P$ contribution in column $B$, on rows $a,b$, is
$$
 v_P=(s(y+\alpha x),p)^t .
$$
Both terms meet this column and have independent left vectors. Thus their contribution in any other column is a fixed linear map of $v_P$, diagonal in that same left basis. Similarly for $L$ read row $h$ in order $F,H$ as $v_L=(t+\delta u,l)^t$. Contributions in other rows are simultaneous diagonal maps of $v_L$ in a fixed basis. The sole $R$ term has coefficient $w$ when normalized at $dD$.

Comparing column $D$ in $P$ and row $d$ in $L$ forces the respective maps
$$
 K_P=\begin{pmatrix}0&n\\s&-\alpha\end{pmatrix},\qquad
 K_L=\begin{pmatrix}0&m\\s&-s\delta\end{pmatrix}.
$$
For example $aD$ has no $y$, and $bD$ has $y$ with no $x$. Likewise $dF$ has no $t$ and $dH$ has $st$ with no $u$. The $w$ corrections therefore force the entire $R$ term to be
$$
 w(d-na+\alpha b)(D+s\delta H-mF).
$$
Neither map is scalar, so both have distinct eigenvalues in the field. Their discriminants are $\alpha^2+4sn$ and $\delta^2+4sm$. In $\mathbb F_3$ each must be the unique nonzero square, giving
$$
 sn=1-\alpha^2,\qquad sm=1-\delta^2.
$$
In particular every simultaneous diagonal map is a linear combination of the identity and the corresponding $K$.

**Step 3. The middle three terms.** Normalize each $Q$ term at $cC$. Write the three terms as
$$
 \sum_i L_i(a_i a+b_i b+c)(C+h_i H+f_i F),\qquad \sum_i L_i=q .
$$
Here $L_i$ are linear forms in the six output parameters. The other groups contribute no $z$ because their coefficients are spanned respectively by the entries of $v_P,v_L$ and by $w$. Thus the $z$ coefficient on rows $a,b,c$ and columns $C,H,F$ is $\operatorname{diag}(s,s,1)$ from $Q$ alone. The three left and three right vectors are each bases, and all three $z$ weights are nonzero. Denote the three-vector of these weights by $Z$, and write $\langle r\rangle=\sum_i r_i L_i$ for coordinate triples $r$. Products and powers of triples are componentwise.

The vectors $1,b_i,h_i$ (read as lists indexed by $i$) are orthogonal to $Z$ from positions $cC,bC,cH$. Since $1,b$ are independent as lists, $h_i=k b_i+e$ with $k\ne0$. Position $bH$ gives $\sum_i Z_i b_i^2=s/k$. Consequently the $b_i$ are distinct, since two values would make their squares affine linear in them. They run through $0,1,-1$. Write $a_i,f_i$ as quadratics in $b_i$. Comparing the $z$ coefficients at $aC,aH,cF,bF,aF$ successively gives
$$
 a_i=k b_i^2-e b_i+B_0,\qquad f_i=sk b_i^2+J_0,\qquad B_0+sJ_0=-k .
$$
Indeed $b_i^3=b_i$, $b_i^4=b_i^2$ and the constant and linear moments of $Z$ vanish. The last identity is the vanishing quadratic moment coefficient of $a_i f_i$.

**Step 4. Compatibility of the edge terms.** Set $M=\langle b\rangle$, $N=\langle b^2\rangle$, with a subscript on a linear form denoting its coefficient of the indicated variable. At $bC$ only $P,Q$ contribute and $M_t=1$. At $cH$ only $L,Q$ contribute and $(kM+eq)_y=1$. Thus the maps for column $C$ of $P$ and row $c$ of $L$ must be $-K_P/k+\lambda I$ and $-kK_L/s+\mu I$ respectively. Comparing those two entries gives
$$
 \begin{aligned}
 M&=t+(y-\alpha w)/k-\lambda p,\\
 kM+eq&=y+k(t-\delta w)-\mu l.
 \end{aligned}
$$
In particular $e=k\lambda=-\mu$ and $k\delta=\alpha+2e$. The $y$ coefficient of $cF$ is zero, hence $N_y=0$ since $L$ has no $y$. At $aC$ the $y$ coefficient is $s\lambda-e/k=0$. **For $s=-1$ this forces $e=\lambda=\mu=0$**, and $\delta=\alpha/k$. From now on assume this sign. The $t$ coefficient at $aC$ also gives $N_t=0$.

At $bH$ the $Q$ contribution is now $kN$ with no $y,t$. Therefore the $P$ map for column $H$ and $L$ map for row $b$ are scalars, say $h_0 I,j_0 I$, since the nonscalar basis maps have nonzero $y,t$ coefficients in these positions. From $cF$ at $x$ and $aC$ at $u$ one obtains $skN_x+J_0=0$ and $kN_u+B_0=0$. Comparing $bH$ at $x,u$ gives
$$
 h_0=sJ_0,\qquad j_0=B_0.
$$
The $w$ coefficient of $aC$ gives $kN_w=n/k$. Finally $bH$ at $w$ must vanish. Combining all four groups yields
$$
 0=h_0+j_0+s\alpha\delta+kN_w
 =-k+\frac{s\alpha^2+n}{k}
 =-k+\frac{s}{k}.
$$
The last step uses $n=s(1-\alpha^2)$. This requires $k^2=s=-1$, impossible over $\mathbb F_3$. This completes the restricted obstruction.

In particular it would be unsafe to impose the zero pattern separately on candidate dyads in an unrestricted rank search. The proof uses the ternary field essentially, both in the three interpolation nodes and in the eigenvalue constraint. It does not exclude arbitrary length-ten decompositions or establish the same obstruction over $\mathbb Q$.

### 11. What remains for the unrestricted question

The full tensors have equal flattening ranks, determinant factors, minimum output rank and core rank. They differ already in the full rank-four locus, so they cannot be related by invertible mode-preserving changes over $\mathbb F_3$. The linked positions responsible for the extra rank-five slices are also where a rank-ten formula has to coordinate off-diagonal products. The explicit plus formula and the minus obstruction give a stronger comparison than the absence of a length-ten filename.

For a putative ten-term formula the six-dimensional output code in $\mathbb F_3^{10}$ has minimum distance at least three. At every projective parameter its weight must dominate the rank in §7. A systematic choice of six columns leaves a four-column check on each basis vector. From the matrix viewpoint a rank-one spanning space of dimension ten can extend the pencil by only four independent directions. These constraints allow cancellation outside the displayed support. In contrast, the one extra direction in the hypothetical seven-term core sufficed to synchronize all outside generators. Neither the core substitution nor a weight-three assumption for the distinct nine-output problems removes those four directions here.

My prediction is **weakly toward UNSAT** for `wt3_f3_r10_m1`. The two independent reasons to investigate that direction are the larger rank-five locus and the impossibility of the support pattern that works for st3. The remaining possibility is a ten-product identity with cancellations at structurally zero entries. The analysis gives no measured runtime explanation for a particular solver and no proof that such cancellations can always be eliminated. The proved full lower bound is **10**, and the cited length-11 integer metadata is consistent with either outcome. No unrestricted rank-ten witness or proof of a lower bound of 11 is claimed.
