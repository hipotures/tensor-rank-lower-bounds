# Removing emitter trust and tightening ternary contraction proofs

Design study · 28 December 2026 · Lean 4.36.0, core/Std only

**Recommendation.** Certify the actual ordered clauses with a typed semantic trace and an assignment-extension theorem. Keep the existing solver and every useful producer optimization. Start with binary v4 and ternary v2, then test a ternary width-three kernel rule and a sparse fixed-anchor column rule separately. A short proof using the existing $UMV=I$ witness gives the latter rule even without a generalized inverse.

**Evidence labels.** *Source* means an inspected definition or theorem statement, without recompilation or axiom audit. *Proved here* denotes a mathematical argument on paper. *Proposed* denotes an unimplemented interface or proof plan. *Estimate* and *hypothesis* are prospective. The only sources for this study were the relevant TCB, guard, anchor and residual sections of the specified mathematical audit, the requested parts of ContractionSoundness.lean (L), encoder.rs (E) and contraction.rs (C). Nothing here attests to an actual leaf, closure implementation, H emitter, checker dialect, build, timing or historical run.

## 1. Publication boundary and verification architecture

### 1.1 What must be proved

**Proved here, logical reduction.** For a lower bound it suffices to take every hypothetical short decomposition through some covered root to a model of its actual base CNF. At a descendant preserve all inherited literals while extending that model through any extra clauses. Refute each resulting formula and prove the tree covers the root. This is the direction from a decomposition to Boolean satisfiability. A decoder alone proves the opposite implication. Missing redundant clauses can make a refutation harder without invalidating this argument. One unjustified additional clause can invalidate the theorem. Check the exact formula consumed by proof replay, including every extra clause, regardless of which clauses a log appears to use.

| Design | Deliverable, advantages and remaining trust | Estimated incremental Lean source |
|---|---|---:|
| A. Mirrored emitter | Prove generation sound by induction over allocation, tables, loops and caches. Generate the authoritative ordered arrays in Lean or compare Rust output with them. A mirror alone says nothing about Rust execution. A genuine refinement of compiled Rust would additionally require language, arithmetic, allocation and I/O semantics. | 4,000–10,000 lines for a verified mirror plus equality path, excluding Rust semantics |
| B. Semantic trace | Untrusted Rust supplies local algebraic witnesses, definitions and clause reasons. Lean checks the resulting arrays, independent of how directions, pivots, tables or cache hits were discovered. Reuse proofs across versions. | 300–600 lines for a narrow executable checking loop is plausible. Budget 1,800–4,000 total for schemas, invariants, proofs and base plus both contraction variants. |
| C. Second emitter and independent verified refuter | Useful differential test and transitional release. Two unproved emitters can share a wrong normalization. A verified refuter establishes UNSAT of its specific input. It does not show that the input follows from a decomposition. A proved simple emitter can replace B if its own CNF is re-solved or an adequate translation is checked. | Roughly 800–2,000 lines for a reduced, proved base-only generator. Proof regeneration cost unknown. |

**Estimates**, assuming reusable existing algebra and gadgets. For B additionally budget roughly 800–2,500 lines for root transport, H, imports and tree composition depending on reuse. A verified parser, LRAT replay and tensor-specific reductions are separate projects. Counts are planning ranges, not evidence that a 600-line end-to-end kernel proof exists. Choose B for retained large proofs, C as an independent test and fallback for rare legacy branches. Require a supported trace or a new refutation for every earlier dependency too.

A CakeML-based or other verified checker is useful only after identifying its actual theorem, input format, proof dialect, compiled executable correspondence and link to the same input. No checker integration was inspected here. An external program's acceptance bit is insufficient as a Lean premise. For a single Lean theorem use proof reconstruction or a kernel-checked evaluation theorem on the actual data. For a multi-system result state the verified interface and any remaining trusted bridge explicitly. Neither eliminating Rust generation nor replacing the LRAT checker alone removes the closure TCB.

### 1.2 Proposed certificate ABI

Use dimensions indexed by the **permuted core**, and one typed field dispatch at the boundary. The following is schema notation, not compiled Lean. All incoming integers are range-checked before becoming indices. Use Nat for sizes and IDs and a sign bit for literals, converting to the existing signed Lit only by a proved embedding.

~~~text
Goal      = (originalTensor, coreTensor, reductionProofRef, field ∈ {2,3},
             permutation, dims, r > 0, minimality ∈ {m0,m1}, predecessorRef?)
Root      = (goal, fixedA?, fixedB?, bannedA, bannedB, lexStart, Hcert?, coverageRef)
Wire      = (id : positive Nat, sort : bit | nz | neg, meaning : ExprId)
Ref       = const Bool | signed WireId
Trit      = (nz : Ref, neg : Ref) paired by a common field-expression ID
Layout    = factor(axis : Fin 3, coord : Fin d_axis, term : Fin r) → bit or Trit
Direction = (axisPermutation, u, rho, U, V, NB, NC, qB, qC)
Block     = base | H | extras(version, directionRefs)
Def       = primary | gate(op, inputs) | prefix | count | linear | flag
          | choice(group, witnessPosition) | constant
Reason    = tableRow | tensorEntry | fixed | ban | nonzero | norm | lex | Hcmp
          | guard(direction, slack, side, rule, slot?, check?) | choiceClause
Trace     = (rootRef, inheritedEnd, endExclusive, layout, directions,
             definitions, choiceGroups, orderedClauseReasons, orderedCNF)
Node      = (rootRef, parentRef?, pathUnits, children, residualProof?, leafProof?)
~~~

**Proposed invariants.**

1. Decode a concrete tensor and permutation against a Lean goal, not a producer-selected theorem. Check all dimensions, lengths, field reductions, indices, positive rank and coefficient sums. For each direction recompute $M_{bc}=\sum_a u_aT_{abc}$ in the indicated mode order, $UMV=I_\rho$, $N_BM=0$, $MN_C^t=0$. Here $M$ is $d_B\times d_C$, $U$ is $\rho\times d_B$, $V$ is $d_C\times\rho$. These are exactly the lower witness and annihilations in L 50–59, 1013–1025. For the existing implications there is no need to prove optimal rank, enumeration completeness, independence or minimum Hamming weight. Reject zero functional normalization or handle it as a constant. Check every sampled direction separately.
2. Number wires from 1. In a block with previous maximum $n$, allocate only IDs $\ge n+1$ and below the new exclusive end. Preserve every old ID, even unused auxiliaries. Register each output once. Distinct primary bit positions, including trit halves, have distinct IDs. A read alias is a typed reference to a previously established meaning. Require topological dependencies or check a supplied topological order independent of the order of clause occurrences. Rust preallocates some groups. Keep a separate ordered reason cursor. Witness groups allocate their joint choices once per semantic obligation. Disallow cycles, uninitialized outputs, conflicting reuse, zero signs as literals, overflow and accidental reuse across roots. No dependence on host casts, HashMap equality shortcuts or Rust's next-variable convention.
3. Give each expression its meaning over a decomposition. Include root/layout identity, physical axis, term index, coefficient vector and value-vs-nonzero result type in linear references. A cache hit must prove the same meaning, not merely point below the cursor. For F₂ check XOR support including cancellation. For F₃ check the exact field vector $w=w_L+s w_R$ with $s=\pm1$ at every split. A normalized singleton has coefficient 1. Nonzero tests can forget a global nonzero scale. Value tests must restore it. A Boolean literal negation does not negate a trit. C 1021–1121 keeps separate value and nonzero caches. Equivalent values may have different IDs. One trit’s nz wire may serve as a Boolean nonzero reference with a checked coercion.
4. Instantiate local templates on **signed** references by composing signs. Verify tables once by finite enumeration on legal inputs, checking the intended outputs satisfy every clause. For using a table in a reverse implication also reject all wrong outputs, including illegal encodings. E 140–259 skips invalid input pairs, so prove legality where used. Check the actual mapped clauses. Do not trust a minimizer's name or require a proof of minimization. A local rule may instead accept each listed clause as a consequence of the finite relation. Enumerations have at most 64 bit patterns for the arithmetic tables inspected. Keep guards external to the truth table.
5. The ordered formula is authoritative. A reason expands to the next concrete clause or a bounded block, checked for equality. A simpler alternative builds the ordered array from checked reasons and hands that array directly to proof replay. Check the entire cursor, signed literals and variable bounds. Fold known false literals away, drop a known true clause, respect the polarity of the unit-defined truth wire and its complement. An all-false clause becomes the empty clause. It never disappears. Deduplication, tautology removal or reordering must be reflected in the final ordered replay input. No folding from an unproved cache label, BCP prediction or a branch assumption outside its scope.
6. No generic reason for “trusted extra,” free solver unit or arbitrary equality. A tensor-entry reason checks its target and a partition of the $r$ required products by term, with correct axes. A single gate truth table cannot justify the final target sum. Similarly an arithmetic comparison needs a separately checked mathematical premise. Validate **all emitted** constraints. Full coverage of all possible redundant directions is unnecessary. Full coverage of root alternatives and proof obligations is essential.

### 1.3 Local proof obligations specific to this source

**Source and proposed proofs.** E 268–405, 431–863 allocates coordinate-major factors then term indices, shared AB products and per-entry ABC products. Binary base XOR reduces triples until at most four wires remain. This differs from C's two-input parity chain. Certify the small XOR relation and the final constant separately. F₃ encodes $0,1,-1$ by $(0,0),(1,0),(1,1)$, with $(0,1)$ illegal. Check the hand-coded gated product signs as well as table multiplication, pairwise add/sub, terminal one-, two- and three-term sums, and nonzero-only tables. Reject unsupported zero-arity cases. Evaluate prefix-zero and prefix-equality bits as the actual predicates even where their clauses are one-way.

F₃ normalizes **both** input columns at every term including zero index. Divide each nonzero column by its leading coefficient and multiply C by both removed scalars. Use scalar 1 for the zero vector. A bans apply at terms $1,\ldots,r-1$, B bans at $0,\ldots,r-1$. The lex key concatenates A then B only, interleaving nz then neg per ternary coordinate. The start is 1 with either fixed input, otherwise 0. Verify bans survive sorting, especially an asymmetric term-zero exemption. If no anchor is fixed, first prove coverage for the actually sorted tuple with those bans or require empty asymmetric bans. Do not sort a privileged term into the tail without that proof.

**Proved here.** Under m1 an independent lower bound $R_F(T_{\rm core})\ge r$ and a decomposition of length at most $r$ force minimal length $r$. No factor can vanish. Two equal normalized A,B pairs merge by adding their C factors, so strict tail order exists. Under m0 allow zeros and weak order. To pass from shorter lengths explicitly pad and prove the resulting root coverage, including bans and any nonzero anchor. Treat a zero target separately. An m1 refutation cannot discharge m0 without the predecessor. An m0 result covers m1 only through a proved implication for the same mathematical obligation. Imports must bind field, reduction, core, mode, rank, root, layout and assumptions. For positive peel cost require the actual lower-bound reduction proof. A decomposition giving an upper cost is inadequate.


**H preconditions.** L 1623–1640 and 1669–1691 fix both inputs, require both nonzero eigenvalues, a nonempty family closed under composition of effective actions, a total reflexive transitive order, and preservation of admissible inputs. Check the actual automorphisms, $Pa_0=\lambda_Aa_0$, $Qb_0=\lambda_Bb_0$, and comparator action $\lambda_A\lambda_B S$. Use nonzero normalized fixed anchors for this certificate profile. Instantiate bans on projective classes, re-normalize the raw tail and re-sort it. The theorem does not provide these operations or Boolean comparators. A selected subset of leaders follows from a verified enclosing closed family, or separately prove minimum over all eligible normalized decompositions with every comparison mapping back to that set. Never infer closure of a sample. Reject unsupported H traces or reprove without H.

The prior audit's ternary example is decisive for a missing free-input scalar. For $T=2$ in format $1\times1\times1$, fixed $a=1$, normalized free $b=1$, the normalized term has $c=2$. The automorphism $(1,2,2)$ gives effective multiplier $1\cdot2\cdot2=1$. Dropping the middle 2 wrongly compares 2 to 1. This is a containment requirement, not a finding about the present uninspected H implementation. For a free input either disable that comparison or certify its actual normalization scalar and branch preservation. No new H choice can be imposed after freezing a cube merely because it was sound for the whole root.

**Active rows and wires.** L 950–975 filters actual terms by $\alpha_i=u^ta_i\ne0$ and projects unscaled $b_i,c_i$. Define $z_i=[\alpha_i\ne0]$ and $p_i=\sum_{j<i}[z_j]$ as a natural count. Proposed bridge lemma, proved here by prefix induction: filtering the first $i$ slots gives length $p_i$. Appending an inactive term changes neither list nor count. Appending an active term puts exactly that term at position $p_i$ and increments the count. Hence active indices in order give a bijection onto the filtered positions, even for equal terms. Lift a filtered factor witness $f$ by $f'_i=f_{p_i}$ only on active slots, with zero elsewhere. Never index the end position for an inactive suffix. The noncomputable filter in L can stay in a propositional theorem. Computable trace checking needs only field equality, finite indices and local syntax.

C 109–147 implements the recurrence $D_{i,j}=D_{i-1,j}\lor(z_{i-1}\land D_{i-1,j-1})$. Set $D_{i,0}=\top$ and $D_{i,j}=\bot$ for $j>i$. Induction by the same prefix count gives $D_{i,j}=[p_i\ge j]$. Use limit $\min(r+1,\rho+4)$, assert $D_{r,\rho}$ and set $H_j=[k\ge\rho+j]$, false for unreachable thresholds. L 1429–1437 verifies a cell given its value. Supply the entire extension and boundary proof. C skips zero rank and emits a contradiction for $\rho>r$, justified only by a checked witness and $k\le r$. Check this before unsigned indexing.

L 1399–1410 supplies parity extension with AgreeBelow. L 1460–1470 and 1509–1520 assume factors or selector coverage. Assign the nonzero flags to actual positivity and the low-rank flags to actual rank bounds. Use L 1557–1589 for their required combinations. Choose witness factors once per enabled side, legal dummy trits otherwise. For an enabled selector group choose a common annihilator. Disable every unused selector, since its row clauses need not mention the group flag. C 658–904 uses seven binary masks at width three and folds constants. Check all combined masks and signs. Distinct groups cannot alias arbitrary choices. Prove simultaneous extension by assigning primary values, group witnesses and the deterministic gate DAG, then validating every listed reason in that single assignment. This avoids inferring the converse of one-way flags.

### 1.4 Proposed Lean statements and closure

The following quantified contracts describe the proof target. Eligible includes ordered terms, the precise normalized root predicates and any certified leaders. Realizes ties all primary positions to that same ordered list. Set $n$ to one past the largest inherited ID.

~~~text
checkBase G R b = true →
  ∀ ts, Eligible G R ts →
    ∃ σ, Realizes b.layout ts σ ∧ evalCNF σ b.cnf = true

checkExtra G b n e = true →
  ∀ ts σ, Decomposes G ts → Realizes b.layout ts σ →
    ∃ τ, AgreeBelow n σ τ ∧ evalCNF τ e.cnf = true

checkForest G package = true →
  (G.minimality = m1 → RankGE G.field G.core G.r) →
  RankGE G.field G.core (G.r + 1)
~~~

The last contract requires checked root coverage, checked base and extensions, verified UNSAT evidence and checked imports **inside** checkForest. Discharge the predecessor and the reduction proof in a final theorem without oracle flags. The extra theorem needs no equivalence between the base CNF and decompositions for a lower bound. To claim extension for *every* Boolean base model, also show that all such models decode to decompositions satisfying Realizes. Restrict splits to persistent IDs or keep any split-on-extra definitions and their same assignment persistent through the subtree.

**Proved here, closure induction.** From a hypothetical model with the selected terms and parent units, either a child conjunction holds or all child conjunctions fail. In the first case descend preserving the path. In the second the model satisfies the residual consisting of the parent and one disjunction of opposite literals per child. A checked exhaustive split trie can replace this residual proof. Empty children lists require refuting the parent. Demand every child and residual, bind the root, inherited definitions, parent units and ordered clause IDs, reject cycles, missing proofs, unsupported imports and duplicate node identities. An import may reuse a theorem only by exact equality or a proved implication in the required direction. Hashes and status files are transport aids. Do not concatenate leaf logs with different input numbering.

Use the same checked ordered clauses for LRAT replay. If byte parsing is necessary enforce signs, positive bounded IDs, counts, clause terminators including explicit empty clauses, complete consumption and unambiguous record boundaries. Account for all original clause IDs including units, proof deletions, hints, RUP and any RAT dialect actually used. Reject unsupported steps and require checked contradiction for every obligation. Decompression and parsing can be untrusted producers if their resulting terms are independently checked against the exact goal. No external success flag, unchecked native reduction, added axiom or digest comparison closes the kernel theorem. Chunk reflected data into bounded blocks with proved entry/exit invariants and equality of boundary states. Reuse shared prefix theorems instead of elaborating a full DIMACS literal list per leaf. Measure kernel cost separately from compiled checker speed and audit final dependencies.

### 1.5 Cost envelopes

**Derived examples, not measured CNFs.** For binary dimensions $(a,b,c)$ there are $r(a+b+c+ab)+abc(r+t)$ variables before lex, and $3abr+abc(3r+8t+2^{s-1})$ clauses before branch and minimality clauses, where $t$ triple reductions leave $s$ terminal XOR inputs. At $r=14$ the chain lengths are $14,6,2$ ($t=6$). At 13 they are $13,5,3$ ($t=5$). The following are illustrative unpeeled layouts for the requested scales. Substitute the certified core and actual permutation before budgeting a real branch.

| Scale | Assumed $(a,b,c),r$ | Pre-lex variables | Arithmetic clauses | Additional m1, two fixed inputs, no bans or H |
|---|---|---:|---:|---:|
| ss3_f2_r14_m1 | $(6,6,9),14$ | 7,278 | 31,320 | $42+12+12\cdot35=474$ clauses, 132 prefix IDs |
| kt4_f2_r13_m1 | $(6,6,10),13$ | 7,234 | 31,284 | $39+12+11\cdot35=436$ clauses, 121 prefix IDs |

C 18–39, 697–904 gives up to 63 directions in these layouts. Per direction DP costs $4\sum_{i=1}^r\min(i,\rho+4)$ clauses. Each distinct binary parity key of weight $h$ costs $4\max(0,h-1)$ clauses. A deliberately loose no-sharing envelope at $r\le14$, $q_B+q_C\le14$ and maximum dimension 10 is $4\cdot9\cdot14(1+14+14)=14,616$ parity clauses per direction including two seven-mask groups. Allow another 420 DP and under 1,300 guard, factor and selector clauses per direction. This gives order $10^6$ clauses as a conservative cap before arbitrary bans, H and tree replication. Actual reuse can reduce it substantially.

**Estimate.** With bounded-width data, array indexing and interned expression IDs, compiled trace work should scale with total literal occurrences plus definitions, vector checks and small dense matrix products. A target budget of $10^5$–$10^6$ checked clauses/s would mean roughly 0.03–0.32 s for base arithmetic or 1–11 s for a million clauses, excluding I/O, proof replay and elaboration. These are throughput scenarios only. Compile the generic proof library once. Per-instance kernel replay can cost far more, especially with list indexing, copying shared arrays, repeated normalization or giant numeral terms. No credible kernel wall-time estimate follows from the four sources. Pilot one base and 1, 8, 63 directions, recording elaboration, kernel time, maximum memory and amortized time per reused prefix. Require roughly linear growth before attempting a forest. Keep LRAT work separately parameterized by proof steps, scanned hints and live clauses.


## 2. Ternary tightening

### 2.1 Existing constraints and the missing cases

**Source.** C 917–968, 1253–1503 contracts only the first **permuted** mode in v2. It enumerates all projective directions through dimension four. Above four it takes weight one and signed weight two up to 63, so dimension six gives 36 rather than all 364 projective points. Directions of weight three or more and other modes are optional new candidates. In this section $q$ is a projection width, not the field size. For an active list of length $k$, put $P_B=B^tN_B^t$, $P_C=C^tN_C^t$ with $B,C$ the active columns. Let $e_X$ be their ranks and $s=k-\rho$. L 1013–1025 gives $e_B+e_C\le s$ via lower witnesses. The actual clauses need only the following choices of flags, with $E_X=[e_X>0]$, $L_X=[e_X\le1]$.

| Condition | v2 consequence | Additional consequence worth testing |
|---|---|---|
| $s=0$ | Every active projection entry zero | Active columns and rows obey duality, including full-rank square slices |
| $s\le1$ | At least one zero side, both ranks at most one | Include an anchor residual column in a width-two rank-one test |
| $s\le2$ | Both positive implies both at most one | Each side unconditionally at most two |
| $s\le3$ | $L_B\lor L_C$ | Opposite positive implies this side at most two |

Width-zero and automatic low-rank cases are omitted. At width two v2 queries the four common equations $x=0,y=0,x+y=0,x-y=0$. At width at least three it allocates legal field factors $f_i,v_j$ and enforces $p_{ij}=f_i v_j$ under $L_X\land z_i$. Width two does not need stored value rows. L 1235–1268 supplies exactly the relevant witness directions. Binary v4 already exploits a width-three rank-two kernel, whereas ternary v2 stops after the slack-three disjunction. Existing constraints already imply some v3 tests on complete assignments via the tensor equations. The intended gain is earlier propagation.

### 2.2 First candidate, 13 common equations

**Proved here.** A $k\times3$ ternary matrix has rank at most two iff a nonzero common right annihilator exists. Its rows then lie in the two-dimensional kernel of that functional. Conversely a sum of two outer products has a common annihilator of the two right factors by solving two homogeneous linear equations in three unknowns. Normalize the first nonzero coordinate to 1. The complete list is $(1,x,y),(0,1,y),(0,0,1)$ for $x,y\in\mathbb F_3$, giving 13 choices. A rank-two plane determines its unique annihilator line. Arbitrarily deleting selectors from a required group can exclude a valid plane. The analogous count at width two is four and the existing rank-one test is exact. A conic or a preferred subset of directions has no generic coverage theorem here.

**Proposed Lean proof.** Mirror L 1269's binary witness argument. Destructure MatRankLE into two terms and decide the finite lemma for the $27^2=729$ pairs of right vectors, with at most 13 candidate dot-product pairs each. Lift vanishing to each row by distributivity. The reverse implication, if desired, solves for the leading coordinate and expresses all rows via the other two. Only the forward lemma is required for UNSAT transfer.

For a chosen triple of projected coordinates on side X, use $p_{im}=[(m^tN_X)x_i\ne0]$ restricted to those coordinates and computed through the existing cache. Emit

\[
 H_3\lor D_X,\qquad H_4\lor\neg E_Y\lor D_X,\qquad
 \neg D_X\lor\bigvee_{m=1}^{13} t_m,\qquad
 \neg t_m\lor\neg z_i\lor\neg p_{im}.
\]

Here $Y$ is the other side. Omit the second clause if Y has width zero. Materialize its positive flag if needed, or use witnessed positive entries directly. The second clause follows from $s\le3$ and $e_Y\ge1$. A false $H_j$ outside the counter range is correct only when its threshold exceeds $r$. If lower-slack rules already imply the test, it can be skipped. Use a separate selector group per triple. At width greater than three every triple satisfying the test is equivalent collectively to rank at most two, because rank at least three gives three independent columns. Sampling triples gives necessary conditions only. For general width $q$, a common hyperplane tests rank at most $q-1$ with $(3^q-1)/2$ selectors. For lower target ranks use all suitable column subsets, an explicit outer-product factorization, or checked independent kernel vectors. The cost of the full Grassmannian grows rapidly.

**Cost.** One triple needs 14 flag/selector IDs, at most $13r+3$ main clauses (146 at 11, 133 at 10), plus actual linear cache misses. The 13 functionals have support counts 3, 6, 4 at weights 1, 2, 3. From stored value rows one may reuse the three nz bits and construct six pair and four triple queries. For example compute the two signed sums on the first two coordinates as values, use their nz bits, combine those values with the third coordinate for the four triples and use four other pair nz gates. This costs at most ten extra small-table applications per slot, before sharing, with correct signs. Alternatively request normalized combined functionals on the physical factors and compare actual marginal cost. A zero combined functional means an always-false nz test. Cache normalization must not panic. At width three a rank-one alternative picks a projective generator among 13 and tests two annihilators per generator, at most $26r$ guarded rows. Benchmark separately against the existing factorization. It is not a stronger rank-one characterization.

### 2.3 Second candidate, duality and augmented projections

**Proved here, simplification of the audit's generalized-inverse construction.** In active order let $D=\operatorname{diag}(\alpha_i)$, $M=BDC^t$ and use the same checked $UMV=I_\rho$. Put
\[
 L_0=UBD,\qquad R_0=C^tV,\qquad L_0R_0=I_\rho,\qquad K=I_k-R_0L_0 .
\]
Then $K^2=K$, $L_0K=0$, $KR_0=0$ and $K$ projects onto $\ker L_0$ along $\operatorname{im}R_0$. Thus $\operatorname{rank}K=k-\rho$ even when $\rho$ is merely a witnessed lower bound. Take $G=VU$ in the audit's formulas. Checking $MGM=M$ is unnecessary here. In particular $K_{ij}=\delta_{ij}-\alpha_j c_i^tG b_j$ with the scalar on the **column** index.

**Proposed Lean route without rank-nullity.** If $AKB=I_e$, then
\[
 \begin{bmatrix}L_0\\ AK\end{bmatrix}
 \begin{bmatrix} R_0& KB\end{bmatrix}=I_{\rho+e}.
\]
This is a HasRankWitness for $I_k$ of size $\rho+e$. Apply L 442–455 to the $k$ coordinate outer products for $I_k$, with empty projections and trivial size-zero witnesses. Thus $\rho+e\le k$. L 173's mat_rank_le_or_witness yields MatRankLE at each desired slack by contradiction. Formal work consists of block indexing, finite sums, identity decomposition and active-order transport. At slack zero a nonzero entry itself gives a size-one witness, and at slack one an invertible two-by-two submatrix gives size two. Those specializations can avoid a general rank API.

**Cheap fixed-anchor column.** In a root fixing $a_0,b_0$ choose $u$ with $\alpha_0\ne0$. Let $w=VU b_0$. Impose
\[
 H_1\lor[w^tc_0=\alpha_0^{-1}],\qquad
 H_1\lor\neg z_i\lor[w^tc_i=0]\quad(i>0).
\]
If $w=0$ emit $H_1$. For $w=\beta\widehat w$ with leading coefficient $\beta$, the normalized value target is $\alpha_0^{-1}/\beta$. The first test uses both guarded trit bits. Each other test needs only one negative nz literal. A direction costs at most $r(h-1)$ add/sub or nz table applications for weight $h\ge1$, plus $r+1$ clauses (12 and 11 for the two targets). No extra count DP is needed. When B is free, condition the entire rule on a checked equality $b_0=b^*$ or compute the real product. If A is free include the signed $\alpha_0$ predicate, not just activity for the diagonal. A cube-fixed condition must remain in scope. Swapping the two uncontracted axes transposes $M$ and changes which anchor is cheap. Permuting the contracted mode changes the actual terms and may leave both required values unknown.

**Proved here, extension to slack one and two.** For $P_C=C^tN_C^t$, $L_0P_C=UMN_C^t=0$, hence $KP_C=P_C$. Consequently adjoining any columns of $K$ to $P_C$ still gives rank at most $s$. In particular use the anchor residual column
\[
 d_i=[i=0]-\alpha_0 w^tc_i
\]
on active rows for that fixed active anchor. At $s\le1$ combine $d$ with one projected C column in the **four** common-equation test, and at $s\le2$ with two such columns in the **13** test. Use $H_2$ or $H_3$ as the respective disabling literal. These affine tests require the constant at the anchor and no off-anchor bilinear products. For a Lean proof transfer a lower witness through $K[d,P_C]=[d,P_C]$. The symmetric row variant uses $N_BBD$ and $R_0$, retaining $D$. Do not import the opposite-positive refinement for an augmented matrix without a new proof.

At $s\le1$ every selected minor $K_{ij}K_{\ell m}-K_{im}K_{\ell j}$ vanishes. Guard by $H_2$ and inactivity of **each distinct** row and column slot. Use fresh legal gates and guarded equality. An arbitrary sample, or just principal minors, gives necessary conditions. All two-by-two minors characterize rank at most one by solving through a nonzero pivot, treating the zero matrix separately. A Schur complement also needs a certified nonzero pivot or a guarded pivot case and full singular fallback. Over $\mathbb F_3$ there is no general positivity condition. Defer bilinear minors until a measured propagation benefit pays for their gates. Never insert an identity diagonal for an inactive slot.


### 2.4 Anchor, direction and branching policy

**Proposed policy.** Keep three choices distinct. Selecting a contraction or a conditional anchor test is a redundant extension. Moving the root's distinguished term is a coverage decision. Branching is a split requiring both signs or a checked residual. A score justifies none of these logically.

Start from the frozen baseline plus parent units. For each direction use propagated active lower and upper counts $\ell=\#\{z_i\text{ true}\}$ and $h=r-\#\{z_i\text{ false}\}$. For a test with slack cap $t$, skip if $\ell>\rho+t$ and prioritize $h\le\rho+t$. If $h<\rho$, the count alone refutes that assignment. For a conditional test also discard refuted antecedents. For each side let $b_X$ be the rank of the fully determined active projection rows, or the largest certified nonsingular submatrix of determined active entries when partial. Then
\[
 h-\rho-b_B-b_C
\]
is a rigorous remaining excess budget upper bound. Negative means contradiction by Sylvester. Zero prevents any increase in the certified total at that upper count. Recompute using independent pivots, not the number of positive entries. A surviving list of annihilators is also informative. Delete a candidate only for a forced active violation. Zero survivors refute an enabled test and one survivor fixes its equation. These are exact conditional deductions, with no independence assumption on unknown terms.

**Exact computable lookahead, heuristic prediction.** There is no established scalar oracle for best eventual proof time. Measure an exact finite-horizon objective instead. For each parent choose the first eight unresolved primary bits in a frozen order prioritizing occurrences in active predicates and near-threshold checks, breaking ties by ID. Probe the parent and both signs of each bit, with equal probe weights. No probe assignments carry to another probe. Use exhaustive unit propagation to a fixed point with explicit empty-clause handling, on identical old formulas $F$ and $F+\Delta$. Skip probes already conflicting under $F$. For each remaining probe record

* $c=1$ for a new conflict, otherwise 0.
* $p$ equal to the number of newly assigned old primary bits, $a$ the number of newly fixed baseline active or threshold predicates, counting distinct semantic predicates once. Set both to zero on conflict.
* $b$ equal to the decrease in nonnegative excess budget on a fixed common panel of directions, using the same semantic row tests under both assignments. Cap each contribution at $r$ and score zero on conflict. Report an algebraic inconsistency separately unless UP itself refutes it.

One reproducible score for choosing a packet is
\[
 S(\Delta)=
 \frac{\sum_{\rm probes}\big((N+1)c+p+a/4+b/2\big)}
 {1+\Delta\text{ literal occurrences}/1000},
\]
where $N$ counts all primary bits. The weights and denominator are **hypotheses**. The numerator is a deterministic measured gain for these probes. Log its components. Count marginal cache misses and all candidate-generation and probing time. Greedily re-score after each selection because caches and forced assignments interact. Break ties by fewer new IDs, smaller support, larger $\rho$, then mode, direction and anchor tuple in lex order. As a low-overhead control try four reachable fixed-pair directions ordered by decreasing $\rho$ then increasing weight of $VU b_0$. Preselect at most 12 candidates per family before probing, using reachable guards, smaller excess budgets and marginal clause cost. Charge a new threshold DP for any new direction. Use the same rule for selected triples on wider projections, including mode-swapped contractions. An actual sweep of all modes must transport the decomposition along the permutation, with no implicit normalization assumption about C.

For branch selection probe the same persistent variable candidates under both signs on the chosen formula. Let $g_\pm$ be newly fixed primary counts excluding the decision, assigning $N+1$ to conflict. Maximize $(1+g_+)(1+g_-)$, then the smaller gain, then prefer smaller ID. Always retain both children or a proof of the eliminated case. No extra-only literal may escape its defining namespace. Compare this policy separately from the guard change.

For a **new root design** only, the audit's re-selection rule can minimize one key over all eligible normalized and re-sorted decompositions. A checked transformation bringing term $i$ to the fixed pair compares $c_0$ against $s(Pa_i)s(Qb_i)Sc_i$, where $s$ is the removed leading scalar. Every triggered move must preserve the whole branch including the old anchor in the tail. For an A-only root use one consistent joint key or prove compatibility with existing comparisons. This minimum argument is valid by finiteness. Earlier B-orbit exclusion applies conditionally to matching A, and needs new union coverage. Do not mix root redesign into a leaf-level A/B comparison.

### 2.5 Falsifiable paired experiment

**Proposed preregistration.** No run or inventory inspection is claimed. Use only sound, reproducible archived obligations when the experiment is later authorized. Freeze a manifest of exact root and leaf formulas, layouts, signed parent cubes, versions, checker dialect and binary identities. Exclude unsupported symmetry or missing inputs before selection, report counts and never silently substitute a different field, minimality or peel.

1. **Population.** Separate ss3_f3_r11_m0, wt3_f3_r10_m1 and an existing st3 ternary hard-leaf control with its actual target ID and mode recorded. Within each, use historical baseline solver time strata 50–75th, 75–90th and 90–100th percentiles, putting capped cases last with stable ID tie-break. Take eight per stratum by deterministic seeded shuffle (seed 281226), spreading across roots when possible. Use two per stratum for tuning and six for confirmation, keeping related siblings on the same side of the split where possible and disclosing exceptions. If fewer exist, freeze all available leaves and report the shortfall. No claim of statistical power from an undersized panel. Include non-B-split leaves and record how often each guard can fire.
2. **Variants.** A is exactly frozen f3-v2. Pilot B1 adds only the 13-selector test on up to four triples, B2 only up to four fixed-anchor columns, B3 combines those winners and optionally two affine width-two tests. Keep all v2 clauses and IDs. Append fresh intervals and give each configuration a distinct version. Cap additions at 15% of baseline literal occurrences per leaf, skipping entire packets that do not fit. Reserve the same candidate and probe limits above. Select one B on tuning total checked time, break ties by fewer added literals, then freeze it. If no eligible packet exists charge selection overhead and retain the unchanged leaf in the population. No general minors or new H in confirmation.
3. **Pairing.** Run each confirmation leaf twice per arm, once AB and once BA with matched solver seeds 17 and 29 respectively, alternating which order gets which seed by leaf parity. Randomize pair order deterministically. Use fresh processes and output paths, identical machine, dedicated pinned core, fixed memory, solver, proof format, compression, checker settings and worker count. Avoid concurrent paired runs and cross-arm learned clauses. Use a uniform warm-up and cache policy. First run frozen leaves with recubing disabled to isolate guards. Then run the primary end-to-end comparison from identical parent cubes with the same deterministic recube policy, maximum depth four per split batch and the same overall resource cap. Descendant trees may diverge. Require all child proofs plus residual or checked trie coverage. A separate experiment may change the branching policy.
4. **Outcome.** Predeclare 1,800 wall seconds per arm per parent including scoring, construction, simplification, splitting, solving, writing/compressing, reading/decompressing, replaying every required LRAT and checking closure. Time from identical immutable input to verified parent. Include trace checking when implemented in both arms. Until then label results engineering-only. Report stage times, CPU and peak RSS, new literals/variables, cache misses, triggers, survivors, old-bit propagation, conflicts, descendants, proof bytes and replay throughput. Any invalid proof, changed obligation or unexpected SAT is a stop-and-investigate failure, never a speed win. Independently validate a SAT witness against the exact goal. Use PAR-2 of 3,600 seconds for timeout or resource exhaustion, also reporting raw completion rates and both-timeout counts.
5. **Decision.** Average each arm's two penalized times per parent. Report the ratio of summed B to summed A times per target and pooled, paired log ratios, AB versus BA effects, verification time alone and completion changes. Use 10,000 paired bootstrap resamples clustered by root within target for an uncertainty interval, reporting few-root limitations. Adopt only if the primary pooled ratio is at most 0.90, its 95% upper endpoint is below 1, neither remaining tail regresses above 1.05, st3 stays at or below 1.10, and neither tail loses verified completions. Require zero correctness failures. If the panel cannot support the interval, report inconclusive. Keep v2 by default on a failed or inconclusive test.

**Proposed adversarial tests before timing.** Retain the scalar free-input example as SAT with corrected H. Exercise activity patterns with gaps and repeated factors, both signs of $\alpha_0$, leading coefficient $-1$ in $w$, $w=0$, empty nullspaces, $\rho=r$ and $\rho>r$, singleton and cancelling cache queries, and each of the 13 unique annihilator planes. Mutate traces by swapping axes, reusing an ID, changing a sign or threshold, erasing a required proof obligation and importing an m1 result into an unsupported m0 goal. Require rejection of unsupported meanings and invalid closure evidence. Removing a redundant clause may legitimately leave a weaker certified formula, but its proof must still replay against that exact ordered input.

**Release criterion.** The most economical defensible milestone is a kernel theorem for one complete root with shared base, checked extras, both child and residual closure, and no Rust acceptance assumptions. Scale by reusing that theorem and the prefix certificates. A fast ternary heuristic is independently useful. It changes no publication claim until its actual clauses and the resulting complete proof forest cross the same boundary.


### 2.6 — Scaling `f3-v3` and $\mathbb P^3(\mathbb F_3)$ Pruning to `ss3`/`sw3` at Rank 13

**Derived costs.** For ss3_f3_r13_m1 and sw3_f3_r13_m1 with the two six-dimensional inputs first, the per-packet counts below exclude linear cache misses and any new direction's count DP. The affine tests use a separate enable bit and only their unconditional slack guard.

| Packet | Main clauses at $r=10,11,13$ | Additional work at 13 |
|---|---:|---|
| Width-three projection, both guards | 133, 146, 172 | 13 selectors and one enable, at most 130 small-table calls from stored values |
| Fixed active anchor, $H_1$, $h=\mathrm{wt}(VU b_0)>0$ | 11, 12, 14 | At most $13(h-1)$ linear gates, signed diagonal target |
| Affine pair, $H_2$ | 42, 46, 54 | Four selectors and one enable, $4r+2$ clauses |
| Affine triple, $H_3$ | 132, 145, 171 | Thirteen selectors and one enable, $13r+2$ clauses |

The affine rows also require the residual column and signed combinations with one or two projected columns. These are linear in $r$ for fixed widths. A fixed B and nonzero fixed $\alpha_0$ must actually be available or guarded. The main risk is guard activation. Even at $\rho=6$, the $H_1,H_2,H_3$ tests require at least 7, 6, 5 inactive slots respectively at 13, versus 5, 4, 3 at 11. At $\rho=6$ the DP costs 340 clauses at 13 versus 260 at 11 and 220 at 10. For an input contraction the full nullspace widths are $(6-\rho,9-\rho)$, so even full row rank leaves a C triple.

**Hypothesis.** First test a small scored sample of the $4\binom63=80$ weight-three input directions beyond v2's 36 of 364. Then separately try output contractions on the actual nine-dimensional factor. There are 9,841 projective directions, of which the current helper would take only 63 of 81 weight-one/two candidates if invoked there. A $6\times6$ output slice cannot improve the rank ceiling. At rank six both projections disappear, but the duality test survives if the output anchor coefficient is known or guarded. At lower rank score by reachable slack and cache cost. Reorder the term interpretation locally, retaining original normalization, bans and root IDs. Do not normalize the old C as a new primary input. Benchmark these panels separately under §2.5 before widening them.

**Proved here conditional on the slice lemmas in the companion report.** Let $C$ be the original $9\times13$ output factor matrix. Output concision makes $x\mapsto C^tx$ injective, so take $P$ with rows a basis of $\ker C$. Then $\ker P=\operatorname{im} C^t$. Minimum nonzero slice rank three implies minimum code weight at least three, hence distinct nonzero projective columns. Four collinear columns would give two independent weight-three words on overlapping triples. Each slice must use three independent factors on each side, so both space intersections have dimension at least two, contradicting the classified slice intersection lemma. Each collinear triple therefore yields a rank-three slice with parameter $uv^t$, or also the scalar point for sw3. No minimality premise enters this implication.

**CNF choices.** Directly on C, deleting any two columns must leave rank nine and deleting any four must leave rank at least eight, by restricting the code to the surviving coordinates. Repeated rank witnesses for 78 pairs and 715 quadruples look expensive. An explicit P needs 52 trits and 36 length-13 dot equations $PC^t=0$ (468 products before sharing). Decode each column to one of 40 projective points, accepting **both signs**. For example use 520 exact membership bits, 13 nonempty clauses, $40\binom{13}2=3120$ pair exclusions, 40 exact occupancy ORs and one four-point prohibition per each of the $40\cdot39/(4\cdot3)=130$ lines. Distinctness and no full line already force rank four, since a plane has just 13 points and contains full lines. The layer is sound but its coupling to C may propagate late. Do not independently rescale P columns while holding C fixed.

**Cheaper branching consequence, proved here.** Some triple must be collinear. Otherwise each plane contains at most four chosen points. Indeed a five-point set without three collinear in a ternary plane uses all four lines through each chosen point as secants. From an external point those five points would then be partitioned into pairs, impossible. Each chosen point lies in 13 planes, so $13\cdot13>40\cdot4$ contradicts incidence counting. Thus some classified projective output parameter $x$ has $\mathrm{wt}(C^tx)=3$. Try branching on the 169 rank-one parameters ($13^2$), plus the scalar for sw3, with cached constant linear forms and an exact weight-three counter. This is a covering disjunction, not 169 simultaneous requirements. Alternatively guess one nonzero nine-trit $x$ and check 13 dot products and weight three (117 products). This weaker consequence avoids a full P layer. For configuration roots, certify coverage of all admissible labeled configurations, or prove orbit transport including term order, fixed anchors, signs, bans and H. Left multiplication of P by $\mathrm{GL}_4$ preserves its kernel. Fixing a particular four-column pivot, triple of term indices or output representative requires additional coverage unless justified by checked invariance.

**Proposed Lean contract, unformalized.** For each exact target prove
\[
 \forall ts,\quad |ts|=13\ \land\ \mathrm{evalTerms}(ts)=T\ \Longrightarrow\
 \exists P:\mathbb F_3^{4\times13},\
 \ker P=\mathrm{im}(C(ts)^t)\ \land\
 (\forall i<j,\ \mathrm{rank}\ P_{\{i,j\}}=2)\ \land\
 (\forall I,\ |I|=4\Rightarrow\mathrm{rank}\ P_I\ge3).
\]
Here $P_I$ selects columns. Express lower ranks with HasRankWitness and kernel equality by pointwise membership. For the cheaper version derive $\exists x\ne0,\ \mathrm{Classified}_T(x)\land\mathrm{wt}(C(ts)^tx)=3$. Both need slice proofs beyond L. One additional projective Reason family suffices **with** a shared existential choice group, typed witness references, checked incidence tables and a proved extension for its clauses. Outer root pruning also needs the forest coverage theorem. Section 1.2 needs no dimension or allocation redesign for rank 13. Add rule tags and validation for ternary masks, signed affine constants and the $VU$ column, plus the optional projective witness payload. Bind the actual output axis and version. For m1 independently prove $R_{\mathbb F_3}(T_{\rm core})\ge13$ on each exact core. The $\mathbb P^2(\mathbb F_3)$ length-12 exclusion is one sufficient route, with padding or shorter-length coverage. Any other checked predecessor suffices. Neither a paper argument alone nor the length-13 pruning lemma discharges that dependency.
