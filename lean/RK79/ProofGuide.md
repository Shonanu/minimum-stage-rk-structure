# Guide to the rank proof

Begin with [`rooted_rank`](RK79.lean) to check the statement, then follow [`rank_ge_nine`](RK79/Rank.lean) through the contradiction argument. The proof formalizes the results of Sections 1–5 of *The Final Node, the Column Condition, and a Nonzero Second Weight*, with changes to the linear algebra and case analysis. Write $b(v)$ for $b^\mathsf{T}v$ and $Cv=c\odot v$.

## 1. Order conditions and the finite catalogue

In [Rooted.lean](RK79/Rooted.lean), `Rooted.node` takes a list of subtrees. The recursive functions `size`, `gamma`, and `psi` give the number of vertices, tree density, and stage vector. This formulation follows the usual mathematical definition.

[Basic.lean](RK79/Basic.lean) uses `Tree.leaf`, `Tree.up`, and `Tree.join` for the algebraic argument. The operation `up` adds a new root above a tree, and `join` identifies two roots. Under this identification the edge counts `w` add and the products `d` of subtree sizes over nonroot vertices multiply. The density is $(w+1)d$. The proofs `all_brackets` and `Tree.correspondence` establish representability of every list of subtrees and preservation of all three quantities. The equivalences `seven_iff_rooted` and `E_eq_rooted` follow.

[Catalogue.lean](RK79/Catalogue.lean) generates representatives by edge count, inserting branches at the root. The lemma `Tree.weight` controls their order. For every tree expression, `Tree.represent` finds a catalogue entry of the same order, density, and stage vector. Merging with a zero-edge tree is a separate case. The results `Tree.complete`, `conditions_iff`, and `span_columns` establish coverage of both the order conditions and the stage space. The sorting key controls only the positions of branches. Structural equality identifies duplicates. Using `decide +kernel`, the proofs `Tree.counts`, `Tree.count37`, and `Tree.count85` give the counts $1,1,2,4,9,20,48$ by order and the two prefix lengths 37 and 85.

## 2. Two subspaces under the low-rank hypothesis

In [Basic.lean](RK79/Basic.lean), `Hom A k v r` describes a linear combination of tree expressions of weight $k$ with stage vector $v$ and continuous integral model $rX^k$. From the order conditions, `Hom.eval` gives $b(v)=r/(k+1)$. In particular,

$$
 b(Av)=b(v)-b(Cv)\quad(v\in\mathcal E_5),\qquad
 b(CAv)=\tfrac12\bigl(b(v)-b(C^2v)\bigr)\quad(v\in\mathcal E_4).
$$

The first identity applies initially only on $\mathcal E_5$. For nine stages the full column condition follows once the proof shows that this space is the entire stage space.

In [Flag.lean](RK79/Flag.lean), `Before` means that all components preceding a given row vanish. The proof `strict` rules out $\mathcal E_4=\mathcal E_5$. It chooses the latest possible leading row of a vector detected by the functional $v\mapsto b(v)-b(Cv)$ and uses `fibre` to isolate the part at node 1. This avoids constructing a reduced tableau.

[Spaces.lean](RK79/Spaces.lean) takes $W,R$ to be the full subspaces defined by the constraints. They contain the generating vectors of the original argument.

$$
 W=\{v\in\mathcal E_4:v_1=b(v)=b(Cv)=b(C^2v)=0\},\qquad
 R=\{v\in W:Cv,Av\in W\}.
$$

Here $v_1$ is the first stage in mathematical notation. Set $y=Ac-c^2/2$, $z=Ac^2-c^3/3$, $q=Ac^3-c^4/4$, and $P(X)=4-30X+60X^2-35X^3$. The formal proof places $y,Cy,Ay,z\in R$ and $q,y^2,cP(c)\in W$. The assumption $\dim\mathcal E_5\le8$ implies $\dim\mathcal E_4\le7$. The four vectors $1,c,c^2,c^3$ account for four independent dimensions, leaving $\dim W\le3$.

In [Stable.lean](RK79/Stable.lean), `notStable` excludes $CR\subseteq R$. The proof uses representatives with a prescribed leading row and the antiderivative $X^2(X-x)^2/4$ of $(X-x/2)X(X-x)$. This gives $\dim R\le2$. Both dimension bounds depend on the low-rank assumption.

## 3. The case of linearly independent $Cy$ and $y$

This is the predicate `Multi` in [Low.lean](RK79/Low.lean). The lemmas `Low.third` and `Low.quad` give $W=\operatorname{span}\{y,Cy,C^2y\}$. Since $y^2\in W$, a polynomial $K$ of degree at most two satisfies $y_i=K(c_i)$ at every row with $y_i\ne0$. The argument keeps separate rows even when their nodes coincide.

[Scalar.lean](RK79/Scalar.lean) and [Nodes.lean](RK79/Nodes.lean) apply $cP(c)\in W$ at these rows. Five distinct nodes would force a polynomial $M$ of degree at most two to satisfy $MK=XP$. The lemma `Low.data` extracts a witness from the first nonzero component of $cK(c)-Cy$, and `noFactor` uses it to rule out the factorization. The lemma `twoOff` finds distinct nonzero nodes $d,e$ on rows with $y_i=0$ such that $P(d)=P(e)=0$.

[Cubic.lean](RK79/Cubic.lean), [Delay.lean](RK79/Delay.lean), [Moments.lean](RK79/Moments.lean), and [Multi.lean](RK79/Multi.lean) use cubic polynomials to construct vectors vanishing on an initial segment of rows. The lemma `delayed` computes dimensions by successively taking kernels of linear functionals. The results `twoObstructions`, `ellNz`, and `detNz` provide explicit algebraic certificates for the final nonvanishing tests. The proof `multiImpossible` combines them to obtain a contradiction.

## 4. The case of linearly dependent $Cy$ and $y$

In [Single.lean](RK79/Single.lean), `toSingle` selects the first row $o$ with a nonzero node. Strict lower triangularity gives $y_o=-c_o^2/2\ne0$, so $Cy=c_o y$. Define

$$
 g=c+(2/c_o)y,\qquad Z=Cg/2-Ag.
$$

Then $g_o=0$ and $b(C^m g)=1/(m+2)$ for $0\le m\le5$. The lemmas `eq1` through `eq5` supply five vector identities for elimination. The row order is preserved throughout.

[Pair.lean](RK79/Pair.lean) and [Exception.lean](RK79/Exception.lean) examine the first three distinct nodes $x,t,u$ on rows with $g_i\ne0$. The results `Third.exceptional` and `Third.radau` force the exceptional case at $t$, with $t=2x$ and $P(t)=0$. The lemma `uniqueLast` in [Quartic.lean](RK79/Quartic.lean) then gives

$$
 u=(-39+241t-210t^2)/19.
$$

[Six.lean](RK79/Six.lean) and [Rank.lean](RK79/Rank.lean) set $G=(C-xI)(C-tI)(C-uI)g$. Six constraints on row values leave a space of dimension at most two containing $G,CG,AG$. By `minor_ne` the functionals $b$ and $bC$ separate vectors in this space. The result `twoTests` yields

$$
 AG=\lambda(CG-uG),\qquad \lambda=3-35t/2+245t^2/12\ne0.
$$

Since $b(G)\ne0$, choose the first nonzero component $i$ of $G$. Strict lower triangularity makes component $i$ on the left zero. Yet $G_i\ne0$ implies $c_i\ne u$, so component $i$ on the right is nonzero. The proof `Single.impossible` concludes the contradiction.

## 5. Nine-stage consequences and scope of verification

In [Rank.lean](RK79/Rank.lean), `rank_ge_nine` splits only on `Multi`. The theorem `full_nine` gives $\mathcal E_5=K^9$, and `D_one` extends the first restricted identity to every vector.

[Tableau.lean](RK79/Tableau.lean) evaluates the identity on coordinate vectors to obtain `D1`. If the last weight vanished, `delete_last` would give an eight-stage method of order seven. If the second node vanished, `pair_equal` would force the first two components of every stage vector to agree, contradicting full rank. Applying `D1` to the last column and using $b_9\ne0$ gives $c_9=1$.

All numerical nonvanishing certificates are checked by equalities in a field of characteristic zero. The formal proof assumes no external tree list, report, computation, or output log. To review the mathematical interpretation, check the three recursive definitions in `Rooted`, the direction of matrix–vector multiplication, and the quantifiers in `rooted_rank`.
