# Rank bounds at orders 7 and 8: a blueprint for formalization

*Version of 16 December 2026. This is the blueprint from which `lean/RKRank` was formalized. Sections 1-5 give full proofs. Every polynomial step is an explicit certificate (§6) with cofactors or quotients, checked by the scripts in `certificates/`. Notes marked* Formalization note *record the plan for the Lean code; the Lean development follows the proofs closely but is organized in different modules (see `lean/RKRank/README.md`).*

## 0. Targets, setting and architecture

**Theorem A (order 8).** Let $K$ be a field of characteristic zero, $A\in K^{s\times s}$ strictly lower triangular and $b\in K^s$. Suppose $b^{\mathsf T}\psi(T)=1/\gamma(T)$ for every rooted tree with $|T|\le 8$. Then
$$\dim\mathcal E_6\ge 11,\qquad \mathcal E_6=\operatorname{span}\{\psi(T):|T|\le 7\}.$$
**Corollary A′ ($s=11$).** $\mathcal E_6=K^{11}$, hence $A^{\mathsf T}b=b\odot(\mathbf 1-c)$ (that is, $D(1)$), $b_{11}\ne0$, $c_{11}=1$ and $c_2\ne0$. Also $s\ge 11$.

**Theorem B (order 7, direct proof).** Under the analogous hypothesis for $|T|\le7$, $\dim\mathcal E_5\ge 9$. RK79 (rk79-structure) proved it by contradiction, under the extra hypothesis $\dim\mathcal E_5\le8$. The direct proof of §5 needs no such hypothesis and shares most of its machinery with Theorem A.

**Sources.** Theorem A follows ChatGPT's note *A rank bound at order eight* (in `notes/`); its branch arguments are rewritten in §§4.3-4.4, with certificates. Theorem B follows ChatGPT's direct proof *A rank bound at order seven* (in `notes/`; sections G1-G5, M1-M5, S1-S5, T), rewritten in §5 with certificates.

**Notation.** $c=A\mathbf 1$, $C=\operatorname{diag}(c)$, $\odot$ is the componentwise product, and $b(v)=b^{\mathsf T}v$. A tree $T=[T_1,\dots,T_k]$ has stage vector $\psi(T)=\bigodot_i A\psi(T_i)$, $w(T)=|T|-1$ edges, density $\gamma(T)$ and $\delta(T)=\gamma(T)/|T|$. We write $\mathcal E_j=\operatorname{span}\{\psi(T):w(T)\le j\}$ and $\mathcal P_j(c)=\{p(c):\deg p\le j\}$. The defect vectors are $y=Ac-\tfrac12 c^2$, $z=Ac^2-\tfrac13c^3$, $z_4=Ac^3-\tfrac14c^4$, and $R=\operatorname{span}\{y,Cy,z,Ay\}$.

**Reuse from RK79** (Lean 4.37.0-rc2, Mathlib `0c200c9`). RK79 proves Theorem B by contradiction, under the hypothesis `Low` ($\dim\mathcal E_5\le8$). Much of it carries over:

| RK79 module | What it gives |
| ------------ | ------------------------------------------------------ |
| `Basic` | `V`, `Op`, `Wt`, `Space`; `Tree` (`leaf`, `up`, `join`) with `Tree.val` ($=\psi$), `Tree.w`, `Tree.d` ($=\delta$), `Tree.density`; `E A m`; `Explicit`; `Seven`; `Hom` (homogeneous models) with `Hom.step`, `Hom.prod`, `Hom.eval`; `Seven.d0`, `Seven.d1` (column identities at order 7) |
| `Rooted`, `Catalogue` | rooted trees as lists of subtrees, `Tree.correspondence`; the finite catalogue and the counts 37 and 85 |
| `Flag` | `Before`, `leading`, `pivot`, `Explicit.eq_at` (first nonzero row rule), `extS`, `dimUp`; `strict` ($\mathcal E_4\ne\mathcal E_5$ at order 7) |
| `Spaces`, `Moments` | the subspaces $W$ and $R$ with their generators; the functionals `ell` |
| `Stable` | `notStable`: the argument of Lemma 2.7 at order 7 |
| `Single`, `Pair` | the one-abscissa setting: `g`, `err` ($=\varepsilon$), the moments of $g$; `den` ($=D$), `tValues`, `slopes` (Lemma 3.2) |
| `Concrete`, `Tableau` | matrix forms, `Strict`, the scalar condition list, deleting the last stage |

**Formalization.** `lean/RKRank` proves Theorems A and B on top of RK79, reusing the definitions above. Its main declarations are `RK79.rooted_rank8` (Theorem A), `RK79.Tableau.eleven` (Corollary A′, with stages indexed from 0), `RK79.Tableau.barrier8` and `RK79.barrier200` ($s\ge11$), and `RK79.Direct.rooted_rank` (Theorem B). The modules are `Growth`, `Split7`, `Split8`, `Catalogue8` (§§1-2), `Node7`, `Node8` (§3), `Pivot8`, `Single8`, `EndNode`, `Classes`, `Several8` (§4), `Direct7`, `Multi7` (§5) and `CertS1`-`CertS3`, `CertM1`-`CertM5` (the order-8 certificates of §6), with helper modules. The Lean proof of Theorem B uses exact scalar identities already verified in RK79 in place of the order-7 certificates T1-T9, which remain a check of the paper proof.

## 1. Model calculus

RK79's `Hom A k v r` records a tree expression of weight $k$ with model $rX^k$. Order 8 needs models that are arbitrary polynomials, because the proof applies $A$ and $C$ to combinations of different weights. Write $\mathsf B F=\sum_k F_k/(k+1)$ for the integral over $[0,1]$, and $\mathsf I F=\sum_k F_kX^{k+1}/(k+1)$ for the primitive vanishing at $0$. Both are defined over any field of characteristic zero.

**Definition 1.1 (modelled vector).** $\mathrm{Mod}_j(v,F)$ means: there are trees $T_1,\dots,T_m$ with $w(T_i)\le j$ and scalars $\alpha_i$ such that
$$v=\sum_i\alpha_i\psi(T_i),\qquad F=\sum_i\alpha_i\,X^{w(T_i)}/\delta(T_i).$$
The model need not be unique, and uniqueness is never needed.

*Formalization note.* Define `Mod A j v F` to mean: $\deg F\le j$, and $v=\sum_{k\le j}u_k$ with `Hom A k (u k) (F.coeff k)` for each $k$. This is equivalent to Definition 1.1, because `Hom A k` collects exactly the combinations of trees of weight $k$, with the coefficient of $X^k$ as model. Lemmas 1.2 and 1.3 then follow coefficient by coefficient from `Hom.step`, `Hom.prod` and `Hom.eval`.

**Lemma 1.2 (closure).**
1. $\mathrm{Mod}_0(\mathbf 1,1)$.
2. $\mathrm{Mod}_j$ is closed under linear combinations, and $\mathrm{Mod}_j\subseteq\mathrm{Mod}_{j'}$ for $j\le j'$.
3. $\mathrm{Mod}_j(v,F)\Rightarrow\mathrm{Mod}_{j+1}(Cv,XF)$.
4. $\mathrm{Mod}_j(v,F)\Rightarrow\mathrm{Mod}_{j+1}(Av,\mathsf IF)$.
5. $\mathrm{Mod}_j(v,F)$ and $\mathrm{Mod}_k(u,G)$ imply $\mathrm{Mod}_{j+k}(v\odot u,FG)$.

*Proof.* Item 3 follows from item 5 with $u=c$, since $\mathrm{Mod}_1(c,X)$. For item 4, $A\psi(T)=\psi(\mathrm{up}\,T)$ with $w(\mathrm{up}\,T)=w(T)+1$ and $\delta(\mathrm{up}\,T)=\gamma(T)=\delta(T)(w(T)+1)$, so $X^{w+1}/\delta(\mathrm{up}\,T)=\mathsf I(X^w/\delta(T))$. For item 5, $\psi(S)\odot\psi(T)=\psi(\mathrm{join}(S,T))$; edges add and $\delta$ multiplies (RK79: `Tree.correspondence`). Extend bilinearly. ∎

**Lemma 1.3 (evaluation).** Assume order $p$. If $\mathrm{Mod}_j(v,F)$ with $j\le p-1$, then $b(v)=\mathsf BF$.

*Proof.* $b(v)=\sum\alpha_i/\gamma(T_i)$ and $\mathsf B(X^w/\delta)=1/((w+1)\delta)=1/\gamma$. ∎

**Corollary 1.4 (moments).** If $\mathrm{Mod}_j(v,F)$ and $j+k\le p-1$, then $b(C^kv)=\mathsf B(X^kF)$.

**Corollary 1.5 (column identities).** If $\mathrm{Mod}_j(v,F)$, $q\in K[X]$ and $j+\deg q\le p-2$, then
$$b\bigl(q(C)Av\bigr)=b\bigl(Q(C)v\bigr),\qquad Q(X)=(\mathsf Iq)(1)-(\mathsf Iq)(X).$$

*Proof.* The left side is $\mathsf B(q\,\mathsf IF)$ and the right side is $\mathsf B(QF)$, by Lemmas 1.2 and 1.3. They agree by integration by parts, a polynomial identity. ∎

In particular, $b(Av)=b((I-C)v)$ for $v\in\mathcal E_{p-2}$. So if $\mathcal E_{p-2}=K^s$, then $A^{\mathsf T}b=(I-C)b$. RK79's `Seven.d0` is the case $p=7$, $q=1$.

**Definition 1.6 (defects).** $M'_j=\{v:\mathrm{Mod}_j(v,0)\}$. This is a subspace, and $CM'_j\subseteq M'_{j+1}$, $AM'_j\subseteq M'_{j+1}$ and $M'_j\odot\mathcal E_k\subseteq M'_{j+k}$.

**Lemma 1.7.** $\mathcal E_j=\mathcal P_j(c)+M'_j$, and every $v\in M'_j$ has $v_1=0$.

*Proof.* For a tree $T$, $\psi(T)-\delta(T)^{-1}c^{w(T)}\in M'_{w(T)}$, using the bushy tree with stage vector $c^{w}$ and $\delta=1$. In a zero model the leaf coefficient vanishes (constant term), and $\psi(T)_1=0$ whenever $w(T)\ge1$, by explicitness. ∎

**Lemma 1.8 (low generators).** $M'_2=Ky$, $M'_3=R$, and $M'_4=R+CR+AR+\operatorname{span}\{z_4,\,y\odot y\}$. This is a finite check over the 17 trees with at most five vertices, expanding each $\psi(T)-\delta^{-1}c^{w}$.

## 2. General lemmas (orders 7 and 8; $p$ is the order)

**Lemma 2.1 (first nonzero row rule).** If $v_j=0$ for $j<i$, then $(Av)_j=0$ for $j\le i$. (RK79 `Explicit.eq_at`.)

**Lemma 2.2 (pivots).** For a subspace $S$, call row $i$ a pivot if $\dim S|_{\le i}>\dim S|_{<i}$. Then:
- the number of pivots is $\dim S$;
- the first nonzero row of every nonzero $v\in S$ is a pivot;
- every coset $v+S$ has exactly one representative vanishing on the pivots of $S$.

(Partly in RK79 `Flag`; the last item is new.)

**Lemma 2.3 (nodes from moments).** Let $h\in K^s$. Suppose the Hankel matrix $(b(C^{r+q}h))_{r,q=0}^{m-1}$ is invertible. Then at least $m$ distinct abscissae occur among the rows with $h_i\ne0$. Typical use: $b(C^kh)=1/(k+1)$ or $1/(k+2)$ for $k\le 2m-2$, where the Hankel matrix is a Hilbert-type matrix.

*Proof.* Group the rows by abscissa. Each group contributes a rank-one matrix to the Hankel matrix. ∎

**Lemma 2.4 (strict growth).** For $j\le p-3$, $\mathcal E_j\subsetneq\mathcal E_{j+1}$. RK79's `strict` is the case $p=7$, $j=4$.

*Proof.* If $C\mathcal E_j\not\subseteq\mathcal E_j$, some $Cv$ is new. Otherwise $\mathcal E_j$ is invariant under polynomials in $C$, hence under the projections onto single abscissae (Lagrange interpolation). Put $\lambda(v)=b((I-C)v)$. Since $\lambda(\mathbf 1)=\tfrac12$, we may choose $v\in\mathcal E_j$ with $Cv=uv$, $\lambda(v)\ne0$ and the latest possible first nonzero row $i$. Projection shows that $\lambda$ kills every vector of $\mathcal E_j$ vanishing through row $i$. But $Av$ vanishes through $i$ (Lemma 2.1), while Corollary 1.5 with $q=1$ and $q=X$ gives $\lambda(Av)=\tfrac12(1-u)\lambda(v)\ne0$. Note $u\ne1$, because $\lambda(v)=(1-u)b(v)$. So $Av\notin\mathcal E_j$. ∎

**Lemma 2.5 (test splits).**
- Order 8: the five functionals $v_1,\ b(v),\ b(Cv),\ b(C^2v),\ b(C^3v)$ vanish on $M'_4$ and are injective on $\mathcal P_4(c)$. Hence $\mathcal E_4=\mathcal P_4(c)\oplus M'_4$ and $\dim\mathcal E_4=5+\dim M'_4$.
- Order 7: the four functionals $v_1,\ b(v),\ b(Cv),\ b(C^2v)$ give $\mathcal E_4=\mathcal P_3(c)\oplus W$, where $W=\mathcal E_4\cap\ker$ contains $M'_4+K\,CP(c)$ and $P(X)=4-30X+60X^2-35X^3$.

*Proof.* Vanishing follows from Lemma 1.7 and Corollary 1.4. For injectivity, write $p=Xq$; the Gram matrix $(1/(r+q+2))_{r,q=0}^{3}$ is invertible. At order 7 the kernel on $\mathcal P_4(c)$ is spanned by $CP(c)$. No distinct-node assumption is needed, since injectivity on polynomials also gives $\dim\mathcal P_4(c)=5$. ∎

**Lemma 2.6 ($\dim R\ge2$; order $\ge3$ suffices).** Let $o$ be the first row with $c_o\ne0$. Then $y$ vanishes before $o$, and $y_o=-c_o^2/2$. If $R=Ky$, then $Cy=ay$ with $a=c_o$; and $Ay\in Ky$ vanishes at $o$, so $Ay=0$. Put $g=c+2y/a$. Then $g$ vanishes through $o$, $b(g)=\tfrac12$, and $Ag=\tfrac12Cg$. Let $i$ be the first nonzero row of $g$. Lemma 2.1 gives $(Ag)_i=0$, so $c_i=0$. Then $y_i=0$, because $y$ lives on rows with $c=a\ne0$. Hence $g_i=c_i+2y_i/a=0$, a contradiction. ∎

**Lemma 2.7 (G4).** Let $\mathcal D=M'_4$ (order 8) or $\mathcal D=W$ (order 7). If $U\subseteq\mathcal D$, $CU\subseteq U$ and $AU\subseteq\mathcal D$, then $\dim\mathcal D\ge\dim U+2$.

*Proof* (`proof_guide.tex` G4, `order8.tex` §2; RK79 `Stable.notStable`):
- Let $h$ be the representative of $\mathbf 1+U$ vanishing on the pivots of $U$ (Lemma 2.2). Since $C^kU\subseteq U\subseteq\mathcal D$, we get $b(C^kh)=1/(k+1)$ for $k\le7$ (resp. $6$). By Lemma 2.3, the rows with $h_i\ne0$ carry at least four abscissae.
- Let $i$ be the first row with $h_i\ne0$ and $c_i\ne0$, and put $x=c_i$. Let $j$ be the first row with $h_j\ne0$ and $c_j\notin\{0,x\}$.
- For a polynomial $p$ with $p(0)=0$ and $\deg p\le3$, put $D_p=(\mathsf Ip)(C)h-A\,p(C)h$. With $\mathbf 1$ in place of $h$, the vector has model $\mathsf Ip-\mathsf Ip=0$ and weight at most 4, so it lies in $M'_4\subseteq\mathcal D$. Passing from $\mathbf 1$ to $h$ adds a vector of $U+AU\subseteq\mathcal D$. So $D_p\in\mathcal D$.
- Take $p_1=X$ and $p_2=X(X-x)(X-x/2)$, so that $\mathsf Ip_1=X^2/2$ and $\mathsf Ip_2=X^2(X-x)^2/4$. By Lemma 2.1, $D_{p_1}$ vanishes before $i$ and $(D_{p_1})_i=x^2h_i/2\ne0$. Likewise $D_{p_2}$ vanishes before $j$ and $(D_{p_2})_j=c_j^2(c_j-x)^2h_j/4\ne0$.
- Rows $i$ and $j$ are not pivots of $U$, since $h$ vanishes on those. A nonzero vector of $U$ starts at a pivot (Lemma 2.2), while a nontrivial combination of $D_{p_1}$ and $D_{p_2}$ starts at row $i$ or row $j$. So $D_{p_1},D_{p_2}$ are independent modulo $U$, and $\dim\mathcal D\ge\dim U+2$. ∎

**Corollary 2.8 (order 8).** If $CR\subseteq R$, then $\dim M'_4\ge4$. Otherwise $\dim M'_4\ge\dim R+1\ge3$.

## 3. The one-node relations (shared by orders 7 and 8)

*Setting.* $\dim R=2$, $CR\not\subseteq R$, the defect space $\mathcal D$ ($M'_4$ at order 8, $W$ at order 7) equals $R+CR$, and $y$ is supported on a single abscissa $a$ (so $Cy=ay$). Define $g=c+2y/a$ and $\varepsilon=\tfrac12Cg-Ag=-\tfrac2aAy$. A row is active when $g_i\ne0$; active abscissae are nonzero, since $g$ vanishes on rows with $c_i=0$. Let $x,t,w$ be the first three active abscissae, with first rows $i_x<i_t<i_w$. They exist by Lemma 2.3, since $b(C^kg)=1/(k+2)$.

**Lemma 3.1 (relations).** There are $\gamma\in K$ and polynomials $B,H$ of degree at most 1 with
- (R1) $Ag=\tfrac12Cg-\varepsilon$,
- (R2) $ACg=\tfrac13C^2g-\gamma\varepsilon$,
- (R3) $AC^2g=\tfrac14C^3g+B(C)\varepsilon$,
- (R4) $A\varepsilon=H(C)\varepsilon$.

At order 7 there is also (R5) $P(C)g=L(C)\varepsilon$, from $CP(c)\in W$.

*Proof.*
- $y$ vanishes before $o$, and $y_o=-a^2/2\ne0$, with $a=c_o$.
- $Ay\ne0$: otherwise $Ag=\tfrac12Cg$ and $b(g)=\tfrac12$, which fails at the first nonzero row of $g$, as in Lemma 2.6. $Ay$ vanishes through $o$, so $Ay\notin Ky$. Hence $R=\operatorname{span}\{y,Ay\}$ and $\mathcal D=R+CR=\operatorname{span}\{y,Ay,CAy\}$.
- Note $ACg=Ac^2+2Ay$, $AC^2g=Ac^3+2aAy$ and $C^kg=c^{k+1}+2a^{k-1}y$.
- (R2): write $z=\alpha y+\beta Ay$. At row $o$, $-a^3/3=-\alpha a^2/2$, so $\alpha=2a/3$. Then $ACg-\tfrac13C^2g=z+2Ay-\tfrac{2a}3y=(\beta+2)Ay$, a multiple of $\varepsilon=-\tfrac2aAy$.
- (R3): write $z_4=\alpha'y+(\beta'+\gamma'C)Ay$. At row $o$, $\alpha'=a^2/2$. Then $AC^2g-\tfrac14C^3g=z_4+2aAy-\tfrac{a^2}2y=(\beta'+2a+\gamma'C)Ay$.
- (R4): write $A^2y=\alpha''y+(\beta''+\gamma''C)Ay$. $A^2y$ vanishes at row $o$, so $\alpha''=0$.
- (R1) is the definition of $\varepsilon$. ∎

**Lemma 3.2.** $\gamma=2x/3$, $B(x)=-x^2/2$ and $H(x)=0$. Through row $i_t$, $\varepsilon_i=c_i(3x-2c_i)g_i/(2x)$, and $D=3x-2t\ne0$. Moreover $H(X)=x(X-x)/D$ and $B(X)=-\tfrac12[x^2+x(t-x)(X-x)/D]$.

*Proof.* Put $E(X)=X(3x-2X)/(2x)$.
- *Row $i_x$.* $g$ vanishes before $i_x$, so $Ag$, $ACg$, $AC^2g$ and $A\varepsilon$ vanish there (Lemma 2.1), and $\varepsilon_{i_x}=\tfrac12xg_{i_x}\ne0$. (R2), (R3) and (R4) at row $i_x$ give $\gamma=2x/3$, $B(x)=-x^2/2$ and $H(x)=0$.
- *Through $i_t$.* $(C-x)g$ vanishes before $i_t$, so $A(C-x)g$ vanishes through $i_t$. By (R1) and (R2), $A(C-x)g=C(\tfrac13C-\tfrac12x)g+\tfrac x3\varepsilon$. So $\varepsilon_i=E(c_i)g_i$ for $i\le i_t$.
- *$D\ne0$.* For $i\le i_t$, row $i$ of $A\varepsilon$ only sees rows where $\varepsilon=E(C)g$. Expanding $AE(C)g$ by (R2) and (R3) and using (R4) gives, at the active rows up to $i_t$,
$$\bigl[H(c)+x+B(c)/x\bigr]E(c)=\frac{c^2(2x-c)}{4x}\qquad(c=c_i).$$
At $c=t$ with $D=0$ the left side vanishes, while the right side is $9x^2/32\ne0$. So $D\ne0$.
- *$B$ and $H$.* $AC(C-x)g$ also vanishes through $i_t$. By (R2) and (R3) it equals $\tfrac14C^3g-\tfrac13xC^2g+(B(C)+\tfrac23x^2)\varepsilon$. At row $i_t$ this gives $B(t)=-\tfrac12x^2-x(t-x)^2/(2D)$. The display at $c=t$ then gives $H(t)=x(t-x)/D$. Both polynomials have degree at most 1, so the values at $x$ and $t$ determine them. ∎

**Lemma 3.3.** Put $Z=\varepsilon-C(3x-2C)g/(2x)$ and $N=(C-x)(C-t)g$. Then on every row
$$xAZ+3AN=x(C-t)Z,\qquad \tfrac{12D}{x}AN=3CN-2\bigl[3(t-x)C+t(5x-4t)\bigr]Z.$$
The first nonzero row $j$ of $Z$ satisfies $c_j=t$ and $i_t<j<i_w$, and $t=2x$.

*Proof.*
- *The identities.* Substitute $\varepsilon=Z+E(C)g$ into (R1)-(R4) with the coefficients of Lemma 3.2. Then $AZ=A\varepsilon-AE(C)g$ and $AN=AC^2g-(x+t)ACg+xtAg$ become combinations of $Z$ and $C^kg$. Both identities hold coefficient by coefficient.
- *Where $Z$ starts.* $Z$ vanishes through $i_t$ (Lemma 3.2), and $N$ vanishes before $i_w$, with $N_{i_w}\ne0$. Suppose $Z$ vanishes before $i_w$. Then $AZ$ and $AN$ vanish at $i_w$, and the first identity gives $x(w-t)Z_{i_w}=0$, so $Z_{i_w}=0$. The second identity then gives $3wN_{i_w}=0$, which is false. So $i_t<j<i_w$.
- *$c_j=t$ and $t=2x$.* At row $j$, the vectors $AZ$, $AN$ and $N$ all vanish. The first identity gives $x(c_j-t)Z_j=0$, so $c_j=t$. The second gives $t(2x-t)Z_j=0$, so $t=2x$. ∎

**Lemma 3.4 (closed system, $t=2x$).** $AZ=(x-\tfrac12C)Z+\tfrac3{4x}CN$ and $AN=\tfrac x2(C-t)Z-\tfrac14CN$.

*Proof.* Put $t=2x$, so $D=-x$, in Lemma 3.3. The second identity gives $AN$, and the first then gives $AZ$. ∎

All identities in Lemmas 3.2-3.4 were checked in SymPy: the row conditions of Lemma 3.2 at $x$ and $t$, both identities of Lemma 3.3 coefficient by coefficient, and Lemma 3.4. They also hold on every row of ChatGPT's tableau "Pair". That tableau has $y$ on one abscissa and $\dim M'_4=3$, though not the triple $(8,9,10)$. There $x=1/4$, $t=1/2$, $w=4/7$, and $Z$ starts at row 5, where $c=t$. In Lean these are `linear_combination` steps on row values.

*Formalization note.* State Lemmas 3.2-3.4 for any $A,g,\varepsilon,\gamma,B,H$ that satisfy (R1)-(R4), packaged as a structure `OneNode`, so that orders 7 and 8 share them. RK79's `Pair.tValues` and `Pair.slopes` already prove Lemma 3.2 inside its order-7 `Single` setting.

## 4. Order 8

### 4.1 Reduction

**Lemma 4.1.** If $\dim\mathcal E_6\le10$, then $(\dim\mathcal E_4,\dim\mathcal E_5,\dim\mathcal E_6)=(8,9,10)$, $\dim R=2$, $CR\not\subseteq R$ and $M'_4=R+CR$.

*Proof.* By Lemma 2.5 and Corollary 2.8, $\dim\mathcal E_4\ge8$. Strict growth (Lemma 2.4 with $p=8$, $j=4,5$) then forces the triple. Equality in Corollary 2.8 gives the rest. ∎

### 4.2 Last-pivot lemma

Put $m(v)=(b(v),b(Cv),b(C^2v))$, $H(q)=q_0q_2-q_1^2$ and $\mathcal Jv=CAv-ACv-A^2v$.

**Lemma 4.2.** Assume the triple $(8,9,10)$. Let $f\in\mathcal E_4$ have first nonzero row $i$, and suppose $\mathcal E_4$ already has rank $8$ on the rows $\le i$. Put $r=c_i$ and $h=(C-r)f$. Then:
- $h$ and $Af$ are linearly dependent;
- if both are nonzero, then $H(m(h))=H(m(Af))=0$;
- in all cases, $H(m(f))\,H(m(Af))=0$.

*Proof.*
- **Dependence.** Both $h$ and $Af$ lie in $\mathcal E_5$ and vanish through $i$ (Lemma 2.1). The subspace of $\mathcal E_5$ vanishing through $i$ has dimension at most $9-8=1$.
- **Setup for the second claim.** Suppose $Af=\alpha h$ with both nonzero, and $H(m(Af))\ne0$. The vectors $Af$ and $CAf$ lie in $\mathcal E_6$ and vanish through $i$. Their $2\times2$ moment matrix under $(b,\,bC)$ has determinant $H(m(Af))\ne0$. So they span the subspace of $\mathcal E_6$ vanishing through $i$, which has dimension at most $10-8=2$, and $(b,\,bC)$ is injective on it.
- **$\mathcal Jf$ is zero.** $\mathcal Jf$ lies in that subspace. Its model is zero, because $X\,\mathsf IF=\mathsf I(XF)+\mathsf I^2F$, and it uses at most six edges. So $b(\mathcal Jf)=b(C\mathcal Jf)=0$ (Corollary 1.4), and injectivity gives $\mathcal Jf=0$.
- **Contradiction.** Using $Cf=h+rf$, $0=\mathcal Jf=\alpha(C-r)h-(1+\alpha)Ah$. At the first nonzero row $i'$ of $h$ we have $(Ah)_{i'}=0$, so $c_{i'}=r$. Then $h_{i'}=(c_{i'}-r)f_{i'}=0$, a contradiction. Hence $H(m(Af))=0$, and $H(m(h))=\alpha^{-2}H(m(Af))=0$.
- **Remaining cases.** If $Af=0$, the last claim is trivial. If $h=0$, then $Cf=rf$ and $H(m(f))=r^2b(f)^2-(rb(f))^2=0$. ∎

### 4.3 One-abscissa branch

Source: ChatGPT's order-8 note, §§3-4, rewritten here.

*Setting.* The triple $(8,9,10)$ holds, so Lemma 4.1 gives $\dim R=2$, $CR\not\subseteq R$ and $M'_4=R+CR$. Moreover $y$ is supported on a single abscissa $a$, so $Cy=ay$. Section 3 applies with $\mathcal D=M'_4$, and we keep its notation:
- $g=c+2y/a$ and $\varepsilon=\tfrac12Cg-Ag$;
- the first three active abscissae $x,t,w$, which are distinct and nonzero, with first rows $i_x<i_t<i_w$;
- the vectors $Z$ and $N$, where $Z$ starts at row $j$.

By Lemma 3.3, $t=2x$ and $i_t<j<i_w$. At order 8 the moments $b(C^kg)=1/(k+2)$ hold for $k\le6$.

**Lemma 4.3 (cheap vectors).** For $k\ge1$, $C^kg=c^{k+1}+2a^{k-1}y$ lies in $\mathcal E_{k+1}$ with model $X^{k+1}$, and $g\in\mathcal E_2$ has model $X$. Hence $\varepsilon\in M'_3$, $Z\in\mathcal E_3$, and $N=(C-x)(C-t)g\in\mathcal E_3$ with model $n=X(X-x)(X-2x)$.

*Proof.* $C^ky=a^ky$ and $y\in M'_2$. The rest follows from Lemma 1.2; for instance $\varepsilon$ has model $\tfrac12X^2-\tfrac12X^2=0$ and uses at most 3 edges. ∎

**Lemma 4.4 (six leading rows).** The vectors $\mathbf 1,\ y,\ g,\ (C-x)g,\ Z,\ N$ lie in $\mathcal E_3$ and have first nonzero rows $1<o<i_x<i_t<j<i_w$.

*Proof.*
- $y$ starts at $o$ (Lemma 2.6). $g$ vanishes through $o$, so $i_x>o$.
- Before $i_t$ every active row has abscissa $x$. So $(C-x)g$ starts at $i_t$, with value $(t-x)g_{i_t}\ne0$.
- $Z$ starts at $j$ (Lemma 3.3).
- Before $i_w$ every active row has abscissa $x$ or $t$. So $N$ starts at $i_w$, with value $(w-x)(w-t)g_{i_w}\ne0$. ∎

These six rows are therefore pivots of $\mathcal E_4$ (Lemma 2.2). For $k=4,5$ let $T_k$ be the subspace of vectors of $\mathcal E_k$ that vanish on all rows $\le i_w$. Since $\mathcal E_k$ has rank at least 6 on those rows, $\dim T_k\le\dim\mathcal E_k-6$.

**Lemma 4.5 (the tail of $\mathcal E_4$).** Put $U=(C-w)N$ and $V=AN$. They lie in $T_4$, with models
$$U_*=(X-w)\,n,\qquad V_*=\mathsf In=\tfrac14X^2(X-2x)^2,$$
and $T_4=\operatorname{span}\{U,V\}$ is 2-dimensional.

*Proof.*
- $U,V\in\mathcal E_4$ by Lemma 4.3. $U$ vanishes through $i_w$ because $N$ vanishes before $i_w$ and $c_{i_w}=w$. $V$ vanishes through $i_w$ by Lemma 2.1.
- If $\alpha U+\beta V=0$, the five tests of Lemma 2.5 vanish on it, so its model $\alpha U_*+\beta V_*$, of degree at most 4, is zero.
- Comparing leading coefficients gives $\beta=-4\alpha$. Since $U_*-4V_*=X(X-2x)\big((x-w)X+wx\big)\ne0$ (as $w\ne x$), we get $\alpha=\beta=0$.
- Finally $\dim T_4\le8-6=2$. ∎

**Moment vectors.** For a polynomial $F$ put $M(F)=(\mathsf BF,\mathsf B(XF),\mathsf B(X^2F))$, and
$$u=M(U_*),\quad v=M(V_*),\quad u_C=M(XU_*),\quad u_A=M(\mathsf IU_*),\quad v_A=M(\mathsf IV_*),\quad v_C=M(XV_*).$$
Since $U,V\in\mathcal E_4$ and $CU,AU,AV,CV\in\mathcal E_5$, Corollary 1.4 identifies them with the moment vectors $m(U)$, $m(V)$, $m(CU)$, $m(AU)$, $m(AV)$ and $m(CV)$. The polynomial identity $XV_*=wV_*+\mathsf IU_*+\mathsf IV_*$ gives $v_C=wv+u_A+v_A$. All six vectors are explicit polynomials in $x$ and $w$.

**Lemma 4.6 (moments on $T_5$).** $T_5=\operatorname{span}\{U,V,CU,AU,AV\}$, and $m$ is injective on $T_5$.

*Proof.* $\dim T_5\le9-6=3$, and the five vectors lie in $T_5$ (Lemma 2.1). Certificate S1 (§6) shows that the $3\times5$ matrix $[u\ v\ u_C\ u_A\ v_A]$ has rank 3 when $x\ne0$. So $m$ maps $T_5$ onto $K^3$, and $\dim T_5\le3$ forces injectivity. ∎

**Lemma 4.7 (extra identity).** $(C-w)V=AU+AV$.

*Proof.* Since $N\in\mathcal E_3$, the vector $\mathcal JN=CAN-ACN-A^2N$ lies in $\mathcal E_5$. It vanishes through $i_w$ (Lemma 2.1), and its model is zero, as in Lemma 4.2. So $m(\mathcal JN)=0$, and $\mathcal JN=0$ by Lemma 4.6. Since $CN=U+wN$, we have $\mathcal JN=CV-AU-wV-AV$. ∎

**Lemma 4.8 (which starts first).** Let $i$ be the first row at which $U$ or $V$ is nonzero. Exactly one of $U_i,V_i$ is nonzero. The other of $U,V$ starts at the last pivot of $\mathcal E_4$: $\mathcal E_4$ has rank 8 on the rows up to its first nonzero row.

*Proof.*
- $U$ and $V$ vanish before $i$, so $(AU)_i=(AV)_i=0$, and Lemma 4.7 at row $i$ gives $(c_i-w)V_i=0$. If $V_i\ne0$, then $c_i=w$ and $U_i=(c_i-w)N_i=0$.
- The other vector is nonzero (Lemma 4.5) and starts at some row $i''>i$.
- The eight vectors of Lemmas 4.4 and 4.5 have distinct first nonzero rows $1<o<i_x<i_t<j<i_w<i<i''$. So they form a basis of $\mathcal E_4$, and its rank on the rows $\le i''$ is 8. ∎

**Lemma 4.9 ($U$ cannot start first).**

*Proof.* Suppose $U_i\ne0$. Apply Lemma 4.2 to $f=V$, with $r$ the abscissa of its first nonzero row.
- $(C-r)V$ and $AV$ are dependent, and so are their moment vectors $v_C-rv$ and $v_A$. Hence $\det[v,v_C,v_A]=\det[v,\,v_C-rv,\,v_A]=0$.
- Lemma 4.2 also gives $H(v)\,H(v_A)=0$.
- Certificate S2 shows that these two equations have no common solution with $x\ne0$. ∎

**Lemma 4.10 ($V$ cannot start first).**

*Proof.* Suppose $V_i\ne0$.
- The vectors $U,CU,AU,AV$ lie in $T_5$ and vanish at row $i$, while $V\in T_5$ does not. So they span at most $3-1=2$ dimensions, and by Lemma 4.6 so do $u,u_C,u_A,v_A$. Hence $\det[u,u_A,v_A]=\det[u_C,u_A,v_A]=0$.
- Lemma 4.2 for $f=U$ gives $H(u)\,H(u_A)=0$.
- Certificate S3 shows that these three equations have no common solution with $x\ne0$. ∎

**Proposition 4.11.** Under the triple $(8,9,10)$, $y$ is not supported on a single abscissa. This follows from Lemmas 4.8-4.10.

*Formalization note.* Module `Single8`. The setting is the order-8 instance of `OneNode`. The leading rows and the basis argument of Lemma 4.8 use `Flag`. After Lemma 4.7 everything is a finite computation with moment vectors that are explicit in $x$ and $w$.

### 4.4 Several-abscissae branch

Source: ChatGPT's order-8 note, §§5-6, rewritten here.

*Setting.* The triple $(8,9,10)$ holds, and $y$ is not supported on a single abscissa. Then $y$ and $Cy$ are independent, so by Lemma 4.1
$$R=\operatorname{span}\{y,Cy\},\qquad M'_4=R+CR=\operatorname{span}\{y,Cy,C^2y\},$$
with $y,Cy,C^2y$ independent. Hence the rows with $y_i\ne0$ carry $m_y\ge3$ distinct abscissae. By Lemma 1.8 the vectors $z,Ay,ACy,A^2y,z_4,y\odot y$ all lie in $M'_4$.

**Lemma 4.12 (defect polynomial).** $y\odot y=K(C)y$ for a nonzero polynomial $K$ of degree at most 2. So on every row, either $y_i=0$ or $y_i=K(c_i)\ne0$.

*Proof.* $y\odot y\in M'_4$ gives $K$. If $K=0$, then $y\odot y=0$ and $y=0$, but $y_o\ne0$. On a row with $y_i\ne0$, $y_i^2=K(c_i)y_i$. ∎

**Definition 4.13 (classes).**
- The class of row $i$ is the pair $(c_i,y_i)$. It is a *defect class* if $y_i\ne0$ and a *zero-defect class* otherwise.
- Each node carries at most one class of each kind, so a class is named by its kind and its node.
- A vector is *class-constant* if $v_i$ depends only on the class of row $i$.
- The weight of a class $\kappa$ is $\beta_\kappa=\sum_{i\in\kappa}b_i$. For class-constant $v$, $b(v)=\sum_\kappa\beta_\kappa v_\kappa$.
- Classes are ordered by their first rows. The first is the zero-defect class at node 0, which contains row 1.
- A class-constant vector vanishes on a class as soon as it vanishes at the first row of that class.

*Formalization note.* Classes are the elements of the finite set of values of $i\mapsto(c_i,y_i)$, and weights are `Finset` sums over its fibres.

**Lemma 4.14 (class facts).**
1. $\mathcal E_4=\{p(c)+l(C)y:\deg p\le4,\ \deg l\le2\}$, and it is class-constant.
2. $M'_4$ vanishes on zero-defect rows. So on a zero-defect row $i$, $(A\,q(c))_i=(\mathsf Iq)(c_i)$ for $\deg q\le3$, and $(Ay)_i=(ACy)_i=0$.
3. Let $v$ and $Av$ be class-constant, and let $\kappa$ be a class. If $v$ vanishes on every class that appears before $\kappa$, then $Av$ vanishes on $\kappa$ and on every class that appears before $\kappa$.

*Proof.* (1) is Lemma 2.5. For (2), $Ac=\tfrac12c^2+y$, $Ac^2=\tfrac13c^3+z$ and $Ac^3=\tfrac14c^4+z_4$, while $z$, $z_4$, $Ay$ and $ACy$ lie in $M'_4$. For (3), $v$ vanishes on all rows before the first row of $\kappa$; apply Lemma 2.1 there and use class-constancy. ∎

**Lemma 4.15 (the vector $W$).** Put $W=K(c)-y\in\mathcal E_2$. Its model is $K$.
- $W$ vanishes on defect rows, and $W_i=K(c_i)$ on zero-defect rows.
- $W,CW,C^2W$ are independent.
- Call a zero-defect node $\nu$ a *support node* if $K(\nu)\ne0$. There are at least three support nodes.

*Proof.* In $\mathcal E_4=\mathcal P_4(c)\oplus M'_4$, the $M'_4$-components of $W,CW,C^2W$ are $-y,-Cy,-C^2y$, which are independent. If $W$ lived on at most two nodes, $C^2W$ would lie in $\operatorname{span}\{W,CW\}$. ∎

**Lemma 4.16 ($K(0)\ne0$).**

*Proof.*
- There is a nonzero zero-defect node, since there are three support nodes. Let $d$ be the first to appear, with first row $i_d$.
- Suppose $K(0)=0$. Every row before $i_d$ is either a defect row, where $W=0$, or a zero-defect row at node 0, where $W=K(0)=0$. So $W$ and $CW$ vanish before $i_d$.
- Lemmas 2.1 and 4.14(2) give $0=(AW)_{i_d}=\int_0^dK$ and $0=(ACW)_{i_d}=\int_0^dXK$.
- For $K=k_1X+k_2X^2$ this is a linear system with determinant $d^6/72\ne0$. So $K=0$, contradicting Lemma 4.12. ∎

From now on $k=K/K(0)=1+pX+qX^2$, and node 0 is a support node.

**Lemma 4.17 (not exactly three support nodes).** If $\mathcal E_5$ is class-constant, $W$ does not have exactly three support nodes.

*Proof.* Suppose the support nodes are $0,d',e'$, in order of first appearance.
- Every row before $i_{d'}$ has $W=0$ or $c=0$, so $CW$ vanishes before $i_{d'}$. Hence $0=(ACW)_{i_{d'}}=\mathsf I(XK)(d')$. Dividing by $K(0)d'^2$ gives $\tfrac12+\tfrac13pd'+\tfrac14qd'^2=0$.
- $v=C(C-d')W\in\mathcal E_4$ lives on the class $e'$ only, and its model is $K(0)\varphi$ with $\varphi=X(X-d')k$. Since $(C-e')v=0$, Corollary 1.4 gives $\mathsf B[X^m(X-e')\varphi]=0$ for $m=0,1,2$.
- $v$ vanishes before $i_{e'}$, so $Av$ vanishes on the classes $0,d',e'$ (Lemma 4.14(3)). Hence $W\odot Av=0$.
- This vector lies in $\mathcal E_7$ with model $K\cdot\mathsf I(K(0)\varphi)$, so Lemma 1.3 gives $\mathsf B[k\,\mathsf I\varphi]=0$. Integrating by parts with $L=\mathsf Ik$ gives $\mathsf B[\varphi\,(L(1)-L)]=0$.
- $L-L(e')$ is $(X-e')$ times a quadratic, so the second item gives $\mathsf B[\varphi\,(L-L(e'))]=0$. Hence $(L(1)-L(e'))\,\mathsf B\varphi=0$.
- If $\mathsf B\varphi=0$, the second item gives $\mathsf B[X^m\varphi]=0$ for $m\le3$. Since $\varphi=X\cdot(X-d')k$, the weight-$X$ Gram matrix (determinant $1/423360000$) forces $(X-d')k=0$, which is false. So $L(1)=L(e')$.
- The three moment equations, the first item and $L(1)=L(e')$ have no common solution: certificate M1. ∎

**Lemma 4.18 ($m_y\le5$).**

*Proof.* Suppose $m_y\ge6$.
- On defect rows, $\mathcal P_5(c)\subseteq\mathcal E_5$ has rank 6 (Vandermonde). So the subspace of $\mathcal E_5$ vanishing on defect rows has dimension at most $9-6=3$.
- That subspace contains $W,CW,C^2W,C^3W$. So $C^3W\in\operatorname{span}\{W,CW,C^2W\}$, and $W$ has at most three support nodes, hence exactly three.
- The class-constant space $\mathcal P_5(c)+\operatorname{span}\{W,CW,C^2W\}$ has dimension $6+3=9$, so it equals $\mathcal E_5$.
- Lemma 4.17 now gives a contradiction. ∎

**Lemma 4.19 (weights).** Every defect class has weight 0. At least four nonzero zero-defect nodes have nonzero weight.

*Proof.* $b(C^my)=0$ for $m\le5$ (Corollary 1.4), that is, $\sum\beta_\kappa K(\nu_\kappa)\nu_\kappa^m=0$ over the $m_y\le5$ defect classes. Vandermonde gives $\beta_\kappa K(\nu_\kappa)=0$. Then $b(c^{r+s+1})=1/(r+s+2)$ for $r,s\le3$ is a sum over zero-defect classes, and Lemma 2.3, applied to these class sums with the weight-$X$ Hilbert matrix, gives four distinct nonzero nodes of nonzero weight. ∎

So $b(v)$ is a sum over zero-defect classes whenever $v$ is class-constant. Let $d,e$ be the first two nonzero zero-defect nodes, with first rows $i_d<i_e$.

**Lemma 4.20 (defect classes before $d$).** At least three defect classes appear before $i_d$. Suppose exactly three do, and put $\Phi=\tfrac14X^2(X-d)^2$. Then:
- some affine $l$ makes $F=\Phi'(c)-l(C)y$ vanish on these three classes and on the zero-defect classes at $0$ and $d$;
- a fourth defect class appears before $i_e$;
- $AF\in\mathcal E_4$ has model $\Phi$, and it vanishes on the classes at $0$ and $d$ and on the first four defect classes.

In particular $m_y\ge4$.

*Proof.*
- The rows before $i_d$ are zero-defect rows at node 0 and defect rows. For a defect class $\kappa$ with node $\nu_\kappa$ and defect $Y_\kappa=K(\nu_\kappa)$, let $\alpha_\kappa=\sum a_{i_d,k}$ over the rows $k<i_d$ in $\kappa$. Row $i_d$ is zero-defect, so Lemma 4.14(2) gives
$$\textstyle\sum_\kappa\alpha_\kappa\nu_\kappa=(Ac)_{i_d}=\tfrac12d^2,\qquad\sum_\kappa\alpha_\kappa Y_\kappa=(Ay)_{i_d}=0,\qquad\sum_\kappa\alpha_\kappa\nu_\kappa Y_\kappa=(ACy)_{i_d}=0.$$
- With at most two classes, the last two equations force $\alpha=0$ (for two classes their determinant is $Y_1Y_2(\nu_2-\nu_1)\ne0$). This contradicts the first.
- With exactly three classes, $\alpha\ne0$ is orthogonal to $Y$, $\nu Y$ and $\Phi'(\nu)$, because $\sum_\kappa\alpha_\kappa\Phi'(\nu_\kappa)=(A\Phi'(c))_{i_d}=\Phi(d)=0$. So $\Phi'(\nu)$ lies in the span of the independent vectors $Y$ and $\nu Y$, which gives $l$. As $\Phi'(0)=\Phi'(d)=0$, $F$ vanishes on the five classes listed.
- On zero-defect rows $AF=\Phi(c)$ by Lemma 4.14(2). At $i_e$ this is $\Phi(e)\ne0$, so some row before $i_e$ lies outside the five classes, and it must be in a new defect class. Let $\kappa_4$ be the first such class to appear.
- $F$ vanishes on all rows before the first row of $\kappa_4$, so $AF$ vanishes on $\kappa_4$ and on every class before it (Lemma 4.14(3)). ∎

**Lemma 4.21 (shape when $m_y\in\{4,5\}$).**
- There are exactly five zero-defect classes, at nodes $0,d,e,f,g_0$ in order of first appearance, and $d,e,f,g_0$ have nonzero weight.
- $\mathcal E_5=\mathcal P_5(c)+\operatorname{span}\{y,Cy,C^2y,C^3y\}$ is class-constant.
- $W$ has at least four support nodes.

*Proof.* Count ranks on one row per class. $\mathcal P_5(c)$ has rank $\min(6,Z)$ on the $Z$ zero-defect classes. The vectors $C^my$ ($m\le3$) vanish there and have rank 4 on the $m_y\ge4$ defect classes. So $\min(6,Z)+4\le9$, and $Z\le5$. Lemma 4.19 gives $Z\ge5$ (four nonzero nodes and node 0). So $Z=5$, all four nonzero nodes have nonzero weight, and the class-constant space above has dimension 9, so it is $\mathcal E_5$. Lemmas 4.15 and 4.17 give at least four support nodes. ∎

**Lemma 4.22 (two-node test).** Let $l\ne r$ be nonzero zero-defect nodes. Suppose $v\in\mathcal E_4$ vanishes on every zero-defect class except those at $l$ and $r$, and $Av$ vanishes on every zero-defect class except the one at $r$. Then $(1-u)\,v_u=0$ for $u\in\{l,r\}$.

*Proof.*
- Use Corollary 1.5 with $q=X-r$ and $q=X^2-r^2$ ($4+2\le6$). The left sides vanish, since $q(C)Av$ is class-constant and zero on every zero-defect class.
- With $\omega_u=\beta_uv_u(1-u)$, the right sides give
$$\textstyle\sum_{u\in\{l,r\}}\omega_u(1+u-2r)=0,\qquad\sum_{u\in\{l,r\}}\omega_u(1+u+u^2-3r^2)=0.$$
- The determinant is $(r-1)(l-r)^2$. If $r\ne1$, both $\omega_u$ vanish. If $r=1$, then $\omega_r=0$ trivially, and the first equation reads $\omega_l(l-1)=0$.
- The weights at $l$ and $r$ are nonzero (Lemma 4.21). ∎

**Lemma 4.23 (the functional $\mathfrak D$).** Put $Q(X)=\int_X^1(u-f)(u-g_0)\,du$ and $\mathfrak D(P)=\mathsf B[PQ]$. If $v_*\in\mathcal E_4$ vanishes on all rows before $i_e$ and has model $P$, then $\mathfrak D(P)=0$.

*Proof.* $Av_*$ vanishes on the classes at $0,d,e$ (Lemma 4.14(3)). So $(C-f)(C-g_0)Av_*$ vanishes on all zero-defect classes, and $b$ of it is 0. Its model is $(X-f)(X-g_0)\,\mathsf IP$, with $4+1+2=7$ edges. Integration by parts turns $\mathsf B[(X-f)(X-g_0)\,\mathsf IP]$ into $\mathsf B[PQ]$. ∎

**Lemma 4.24 (quadrature).** Summing over zero-defect classes, $\sum\beta_\nu\nu^m=1/(m+1)$ for $m\le7$. Hence $\mathsf B[X^m(X-d)(X-e)(X-f)(X-g_0)]=0$ for $m=1,2,3$. If one of $f,g_0$ equals 1, then $d$, $e$ and the other one are the three roots of $R=(2X-1)(7X^2-7X+1)$.

*Proof.*
- The first claim is $b(c^m)=1/(m+1)$, with the defect classes weightless.
- A polynomial of degree at most 7 that vanishes at all five nodes therefore has $\mathsf B$ equal to zero.
- If $\{f,g_0\}=\{1,z\}$, then $\mathsf B[X(1-X)(X-d)(X-e)(X-z)\,s]=0$ for $\deg s\le2$. So the monic cubic $(X-d)(X-e)(X-z)$ is orthogonal to the quadratics for the weight $X(1-X)$. That cubic is $R/14$ (the Lobatto case). ∎

**Proposition 4.25 (four defect classes before $e$).** It is impossible that exactly four defect classes appear before $i_e$.

*Proof.* Choose a nonzero $v\in\mathcal E_4$ that vanishes on these four classes and on the classes at $0,d,e$: seven conditions on an 8-dimensional space. $v$ does not vanish at both $f$ and $g_0$. Otherwise $v=p(c)+l(C)y$ with $p$ vanishing at five nodes, so $p=0$, and then $l(C)y$ vanishing on four defect classes forces $l=0$. There are two cases.
1. *No intervening class.* Suppose $v$ vanishes on every defect class that appears before $i_f$. This holds if $m_y=4$, if the fifth class appears after $i_f$, or if $v$ can be chosen to vanish on it. Then $v$ vanishes before $i_f$, so $Av$ vanishes on the classes at $0,d,e,f$. Lemma 4.22 with $r=g_0$ and $l=f$ shows that one of $f,g_0$ equals 1.
2. *An intervening class.* Otherwise the fifth defect class, at some node $r$, appears between $i_e$ and $i_f$. The vectors satisfying the seven conditions are the multiples of $v$, and $v$ is nonzero on that class. So $v$ starts at the first row of that class, which is the last pivot of $\mathcal E_4$. Apply Lemma 4.2 with $h=(C-r)v$.
   - If $h\ne0$: $h$ vanishes on all classes except those at $f$ and $g_0$, and $Av$ is a multiple of $h$. If $Av\ne0$, then $H(m(h))=\beta_f\beta_{g_0}h_fh_{g_0}(f-g_0)^2=0$, so $h$ and $Av$ live on one of $f,g_0$. Lemma 4.22, with $r$ that node, shows that one of $f,g_0$ equals 1. If $Av=0$, Lemma 4.22 applies directly.
   - If $h=0$: $v$ lives on node $r$, so $r\in\{f,g_0\}$; call the other node $l$. Corollary 1.5 with $q=(X-r)(X-l)$ gives $\beta_rv_r\int_r^1(X-r)(X-l)\,dX=0$, that is, $(1-r)^2(2+r-3l)=0$. So $r=1$ or $l=(2+r)/3$.

So either one of $f,g_0$ is 1, or $\{f,g_0\}=\{r,(2+r)/3\}$. Now collect equations from Lemma 4.23:
- If exactly three defect classes appear before $i_d$, $AF$ (Lemma 4.20) vanishes before $i_e$, so $\mathfrak D(X^2(X-d)^2)=0$.
- If four do, $C(C-d)W$ and $A(CW)$ vanish before $i_e$ (Lemma 4.14(3)), so $\mathfrak D(X(X-d)k)=\mathfrak D(\mathsf I(Xk))=0$. Also $\tfrac12+\tfrac13pd+\tfrac14qd^2=0$, as in Lemma 4.17.

With Lemma 4.24, these contradict the four certificates:
- M2: one node is 1, three classes before $d$;
- M3: one node is 1, four classes before $d$;
- M4: $l=(2+r)/3$, three classes before $d$;
- M5: $l=(2+r)/3$, four classes before $d$. ∎

**Proposition 4.26 (five defect classes before $e$).** It is impossible that all five defect classes appear before $i_e$.

*Proof.*
- *$K(d)\ne0$.* Suppose $K(d)=0$. Then $CW$ vanishes before $i_e$, so $ACW$ vanishes on the classes $0,d,e$ and on all five defect classes.
  - Write $ACW=\mathsf I(XK)(c)+\lambda(C)y$. On the five defect nodes, $\mathsf I(XK)+\lambda K$ has degree at most 4 and five roots. So $K$ divides $\mathsf I(XK)=X^2(\cdots)$.
  - As $K(0)\ne0$, $\mathsf I(XK)=\sigma X^2K$. Differentiating and comparing coefficients forces $K$ to be constant, so $K(d)=K(0)\ne0$.
- *The last pivot.* The vectors of $\mathcal E_4$ vanishing on the five defect classes and on the classes $0,d$ are the multiples of $v=C(C-d)W$.
  - Write such a vector as $p(c)+l(C)y$. The five defect conditions give $p=-lK$, so the vector is $-l(C)W$, and the conditions at $0$ and $d$ give $l(0)=l(d)=0$.
  - These conditions say exactly that the vector vanishes before $i_e$. So $v$ starts at the last pivot of $\mathcal E_4$. Let $r$ be the node of its first row.
- $v$ lives on the support nodes among $e,f,g_0$, and there are at least two of them (Lemma 4.21).
- *Two support nodes $r,l$.* $(C-r)v$ lives on $l$, and by Lemma 4.2 so does $Av$ (or $Av=0$). Lemma 4.22 then forces both values of $v$ to sit at node 1, which is impossible.
- *Three support nodes.* $(C-r)v$ is nonzero on two nodes, so $H(m((C-r)v))\ne0$, and Lemma 4.2 gives $Av=0$. Corollary 1.5 with $q=1,X,X^2$ gives $\sum_u\beta_uv_u(1-u)u^m=0$ for $m=0,1,2$ over the three nodes. Vandermonde gives $(1-u)v_u=0$ for each of them. At most one of them is 1, a contradiction. ∎

**Conclusion of §4.4.** By Lemmas 4.18 and 4.20, four or five defect classes appear before $i_e$, and Propositions 4.25 and 4.26 exclude both. ∎

*Formalization note.* Two modules:
- `Classes`: Definition 4.13, Lemma 4.14, class sums, and the first-row rule for classes;
- `Several8`: the rest, with the case splits by first appearance and the certificates M1-M5 (`CertM1`-`CertM5`).

### 4.5 Conclusion

If $\dim\mathcal E_6\le10$, Lemma 4.1 gives the triple $(8,9,10)$. Then $y$ lives either on one abscissa or on several, and Proposition 4.11 and §4.4 exclude both. This proves Theorem A. Corollary A′ follows as in RK79 `Tableau.nine`:
- full rank of $\mathcal E_6$ gives $D(1)$ (Corollary 1.5);
- $b_{11}=0$ would leave a ten-stage method of order 8, contradicting Theorem A;
- $D(1)$ in the last column gives $c_{11}=1$;
- $c_2=0$ would make the first two stage components equal.

Note: Ketcheson's `rk-stage-bounds` repository already proves $s\ge11$ for order 8 in Lean (`RKBound.B85`, `butcher1985_holds`, via caterpillar conditions). Our formalization derives $s\ge11$ from Theorem A and does not depend on his modules. It cites his as the prior formalization of $s\ge11$. What is new here is the rank bound and $D(1)$ at $s=11$. If we later treat order 9 starting from 13 stages, his result $s\ge p+4$ for $p\ge9$ is a new theorem in its own right and should be cited as such.

## 5. Order 7 by the direct proof

Source: ChatGPT's direct proof (in `notes/`), rewritten here. Unlike RK79's proof, this one never assumes $\dim\mathcal E_5\le8$: every case exhibits nine independent vectors.

*Setting.* The order is 7 ($p=7$). Put $P(X)=4-30X+60X^2-35X^3$, so that $\mathsf B[X^{j+1}P]=0$ for $j=0,1,2$. As in Lemma 2.5, let
$$W=\{v\in\mathcal E_4:\ v_1=b(v)=b(Cv)=b(C^2v)=0\},\qquad k=\dim W,\qquad r=\dim R.$$
(The vector $W$ of §4.4 does not occur in this section.)

### 5.1 General part

**Lemma 5.1 (general bounds).**
1. $\mathcal E_4=\mathcal P_3(c)\oplus W$, so $\dim\mathcal E_4=4+k$, and $M'_4+K\cdot CP(c)\subseteq W$ (Lemma 2.5).
2. $\dim\mathcal E_5\ge5+k$ (Lemma 2.4 with $p=7$, $j=4$).
3. $r\ge2$, $k\ge r+1$, and $CR\subseteq R$ implies $k\ge r+2$. Hence $k\ge3$.

*Proof of 3.* $r\ge2$ is Lemma 2.6, and $R+CR\subseteq W$. If $CR\not\subseteq R$, then $k\ge\dim(R+CR)\ge r+1$. If $CR\subseteq R$, Lemma 2.7 applies to $U=R$, because $AR\subseteq M'_4\subseteq W$. ∎

**Proposition 5.2 ($k\ge4$).** $\dim\mathcal E_5\ge9$, by Lemma 5.1(2).

*From here on $k=3$.* Then $r=2$, $CR\not\subseteq R$, $\dim\mathcal E_4=7$ and $W=R+CR$. Let $m$ be the number of distinct abscissae on the rows with $y_i\ne0$. Then $m\ge1$, since $y_o\ne0$.

### 5.2 Several nodes ($k=3$, $m\ge2$)

**Lemma 5.3 (shape).**
- $R=\operatorname{span}\{y,Cy\}$, $W=\operatorname{span}\{y,Cy,C^2y\}$, and $m\ge3$.
- $y\odot y=K(C)y$ and $CP(c)=M(C)y$ for polynomials $K,M$ of degree at most 2, with $K\ne0$.
- *Defect rows* ($y_i\ne0$): $y_i=K(c_i)\ne0$ and $c_iP(c_i)=M(c_i)K(c_i)$.
- *Zero-defect rows* ($y_i=0$): $c_iP(c_i)=0$, and every vector of $W$ vanishes there. So $(A\,q(c))_i=(\mathsf Iq)(c_i)$ for $\deg q\le3$, and $(Ay)_i=(ACy)_i=0$.
- Classes and weights $\beta$ are defined as in Definition 4.13. $\mathcal E_4=\mathcal P_3(c)\oplus W$ is class-constant. Zero-defect nodes lie in $\{0\}\cup\{P=0\}$, so there are at most four zero-defect classes.

*Proof.* As in §4.4: since $m\ge2$, $y$ and $Cy$ are independent, and $W=R+CR=\operatorname{span}\{y,Cy,C^2y\}$; three independent vectors $y,Cy,C^2y$ need three distinct abscissae. The vectors $y\odot y$, $CP(c)$, $z$, $z_4$, $Ay$, $ACy$ all lie in $W$ (Lemma 5.1). $K\ne0$ because $y\ne0$. ∎

**Lemma 5.4 ($m\le4$).** Every defect node is a root of $H=XP-MK$, which has degree at most 4 and is not zero.

*Proof.*
- $F_0=C(K(c)-y)$ vanishes on defect rows and is nonzero. Otherwise $(XK)(c)=Cy\in W\cap\mathcal P_3(c)=0$, so $XK=0$ by the injectivity in Lemma 2.5, contradicting $K\ne0$.
- Let $i$ be the first nonzero row of $F_0$, and $a=c_i$. Row $i$ is zero-defect with $aK(a)\ne0$, so $P(a)=0$, and Lemma 2.1 gives $0=(AF_0)_i=\int_0^aXK$.
- Suppose $H=0$, that is, $MK=XP$. Then $\deg K=2$, and $P=(X-a)Q_a$ with $Q_a=-35X^2+(60-35a)X+(60a-35a^2-30)$.
  - If $K(0)\ne0$: $K$ is coprime to $X$ and to $X-a$, so $K=\kappa Q_a$ with $\kappa\ne0$. Then $0=\int_0^aXK=-\tfrac5{12}\kappa a^2(7a-6)(13a-6)$, so $a\in\{6/7,6/13\}$. But $P(6/7)$ and $P(6/13)$ are nonzero (certificate T2 says the same).
  - If $K(0)=0$: $K=\kappa X(X-r)$ with $P(r)=0$. Then $0=\int_0^aXK=\tfrac1{12}\kappa a^3(3a-4r)$, so $r=3a/4$. Now $P(a)=P(3a/4)=0$ contradicts certificate T1. ∎

**Lemma 5.5 (four zero-defect classes).** Every defect class has weight 0. There are exactly four zero-defect classes, at $0$ and at the three roots of $P$, which we call $d,e,f$ in order of first appearance. All four have nonzero weight, and they form a rule exact to degree 6: $\sum\beta_\nu\nu^j=1/(j+1)$ for $j\le6$.

*Proof.* $b(C^jy)=0$ for $j\le4$, and $m\le4$, so Vandermonde gives $\beta_\kappa K(\nu_\kappa)=0$ for every defect class. Then $b(c^{r+s})=1/(r+s+1)$ for $r,s\le3$ is a sum over zero-defect classes. The $4\times4$ Hilbert matrix forces four distinct zero-defect nodes of nonzero weight (Lemma 2.3). By Lemma 5.3 they are $0$ and three distinct roots of $P$. ∎

**Lemma 5.6 (class-constant vectors).** The space $\mathcal L$ of class-constant vectors has dimension $4+m$ and lies in $\mathcal E_5$.

*Proof.* The $4+m$ vectors $\mathbf 1,c,c^2,c^3,y,Cy,\dots,C^{m-1}y$ lie in $\mathcal E_5$ (as $m\le4$) and are class-constant. They are independent. On the four zero-defect classes, $p(c)+q_0(C)y$ reduces to $p$, which forces $p=0$. Then the $m$ defect classes force $q_0=0$. ∎

**Lemma 5.7 (test).** Put
$$\Lambda(v)=b\big((C-f)v\big)-\sum_{\nu\in\{0,d,e\}}\beta_\nu(\nu-f)\,v_{i_\nu},$$
where $i_\nu$ is the first row of the zero-defect class at $\nu$. Then $\Lambda(\mathcal L)=0$.

Let $G\in\mathcal E_4$ vanish on every class except the zero-defect classes at $e$ and $f$. Suppose $G_i=g(c_i)$ on all zero-defect rows, with $\deg g\le4$. If
$$L_f(g)=\int_0^1(1-X)(1+X-2f)\,g(X)\,dX\ne0,$$
then $AG\in\mathcal E_5\setminus\mathcal L$, so $\dim\mathcal E_5\ge5+m$.

*Proof.*
- For $v\in\mathcal L$, $b((C-f)v)$ is a sum over zero-defect classes in which the class at $f$ drops out, and the other three terms are subtracted. So $\Lambda(v)=0$.
- $G$ vanishes before $i_e$, so $AG$ vanishes at $i_0=1$, $i_d$ and $i_e$ (Lemma 2.1), and $\Lambda(AG)=b((C-f)AG)$.
- Corollary 1.5 with $q=1$ and $q=X$ gives $b((C-f)AG)=\tfrac12\,b\big((I-C)((1-2f)I+C)G\big)$.
- The quadrature of Lemma 5.5 turns the right side into $\tfrac12L_f(g)$; the integrand has degree at most 6. ∎

**Lemma 5.8 (defect classes before $d$).** Let $n$ be the number of defect classes that appear before $i_d$. Then $3\le n\le m\le4$.

*Proof.* As in the first part of Lemma 4.20, which uses only the zero-defect facts of Lemma 5.3. ∎

**Proposition 5.9 ($n=3$).** $\dim\mathcal E_5\ge9$.

*Proof.* Run the construction of Lemma 4.20 with $\Phi=\tfrac14X^2(X-d)^2$; it again uses only the zero-defect facts.
- Some affine $l$ makes $F=\Phi'(c)-l(C)y\in\mathcal E_3$ vanish on the three defect classes and on the classes at $0$ and $d$.
- A fourth defect class appears between $i_d$ and $i_e$, so $m=4$.
- $G=AF\in\mathcal E_4$ vanishes on all four defect classes and on the classes at $0$ and $d$, and $G_i=\Phi(c_i)$ on zero-defect rows.
- Certificate T3 gives $L_f(X^2(X-d)^2)\ne0$ for distinct roots $d,f$ of $P$.

Lemma 5.7 then gives $\dim\mathcal E_5\ge5+4=9$. ∎

**Proposition 5.10 ($n=4$).** $\dim\mathcal E_5\ge9$.

*Proof.* Here $m=4$, and all defect classes appear before $i_d$. Put $F=C(K(c)-y)\in\mathcal E_3$ and $g=\mathsf I(XK)$.
- $F$ vanishes on the defect classes and on the class at $0$, hence before $i_d$. So $G_1=AF\in\mathcal E_4$ vanishes on these classes and on the class at $d$ (Lemma 4.14(3)). On zero-defect rows $(G_1)_i=g(c_i)$, so $g(d)=0$.
- $G_2=(C-d)F\in\mathcal E_4$ also vanishes on all classes except those at $e$ and $f$, and $(G_2)_i=(c_i-d)g'(c_i)$ on zero-defect rows.
- $g$ has degree at most 4, a double root at $0$ and the root $d$. So $g=X^2(X-d)(\alpha X+\beta)$, and $g\ne0$ because $g'=XK\ne0$.
- Certificate T4: the map $g\mapsto\big(L_f(g),\,L_f((X-d)g')\big)$ is injective on $\operatorname{span}\{X^3(X-d),X^2(X-d)\}$, because its determinant $D_2(d,f)$ is nonzero for distinct roots $d,f$ of $P$. So $G_1$ or $G_2$ passes the test of Lemma 5.7. ∎

### 5.3 One node ($k=3$, $m=1$)

*Setting.* $Cy=ay$ with $a=c_o$. Section 3 applies with $\mathcal D=W$:
- (R1)-(R4) hold with the coefficients of Lemma 3.2;
- $t=2x$ and $i_t<j<i_w$ (Lemma 3.3);
- three active abscissae exist, because $b(C^kg)=1/(k+2)$ for $k\le5$ (a $3\times3$ Hankel matrix).

There is also a fifth relation, (R5) $P(C)g=L(C)\varepsilon$ with $\deg L\le1$. Indeed $P(C)g=CP(c)+\tfrac2aP(a)y$ lies in $W=\operatorname{span}\{y,\varepsilon,C\varepsilon\}$ and vanishes at row $o$.

**Lemma 5.11 (the fifth relation).** $P(x)=\tfrac12xL(x)$, $P(t)=L(t)=0$, and $L(X)=-2P(x)(X-t)/x^2$.

*Proof.*
- At row $i_x$, $\varepsilon_{i_x}=\tfrac12xg_{i_x}$ (proof of Lemma 3.2), so (R5) gives $P(x)=\tfrac12xL(x)$.
- At the two rows $i_t$ and $j$, both with abscissa $t$, (R5) reads $P(t)g_i=L(t)\varepsilon_i$. Since $\varepsilon_i=Z_i+E(t)g_i$ and $Z_{i_t}=0$, the matrix $\begin{pmatrix}g_{i_t}&\varepsilon_{i_t}\\g_j&\varepsilon_j\end{pmatrix}$ has determinant $g_{i_t}Z_j\ne0$. So $P(t)=L(t)=0$.
- $L$ has degree at most 1, $L(t)=0$ and $L(x)=2P(x)/x$, with $t-x=x$. ∎

**Lemma 5.12 (the third node).** $\varepsilon_{i_w}=w(t-w)g_{i_w}/t$, $x^3P(w)=w(w-t)^2P(x)$, and $w=W_t=(-39+241t-210t^2)/19$.

*Proof.*
- At row $i_w$, $AN$ vanishes and $N_{i_w}=(w-x)(w-t)g_{i_w}$. With $t=2x$, the second identity of Lemma 3.3 reads $0=3w(w-x)(w-t)g_{i_w}-6x(w-t)Z_{i_w}$. So $Z_{i_w}=w(w-x)g_{i_w}/(2x)$, and $\varepsilon_{i_w}=Z_{i_w}+E(w)g_{i_w}=w(t-w)g_{i_w}/t$.
- (R5) at row $i_w$, with Lemma 5.11, gives $x^3P(w)=w(w-t)^2P(x)$.
- Certificate T5: modulo $P(t)$, $x^3P(Y)-Y(Y-t)^2P(x)\equiv-(15t^2-15t+4)(Y-x)(Y-t)(Y-W_t)$. The leading factor is nonzero (certificate T6). Since $w\ne x,t$, we get $w=W_t$. ∎

**Lemma 5.13 (six pivots).** As in Lemma 4.4, the vectors $\mathbf 1,y,g,(C-x)g,Z,N\in\mathcal E_3$ have first nonzero rows $1<o<i_x<i_t<j<i_w$.

**Lemma 5.14 (three vectors vanishing on those rows).** Put $U=(C-x)(C-t)(C-w)g\in\mathcal E_4$, with model $G=X(X-x)(X-t)(X-w)$, and $m_\ell=\mathsf B[X^\ell G]$.
- $U$, $CU$ and $AU$ lie in $\mathcal E_5$ and vanish on the six rows of Lemma 5.13.
- $b(C^\ell U)=m_\ell$ for $\ell\le2$, and $\Delta=m_0m_2-m_1^2\ne0$ (certificate T7). So $U$ and $CU$ are independent, and no nonzero combination of them has $b(v)=b(Cv)=0$.
- Let $\lambda=3-\tfrac{35}2t+\tfrac{245}{12}t^2$, which is nonzero (certificate T9). Then $V=AU-\lambda(C-w)U$ has $b(V)=b(CV)=0$ (certificate T8, using $b(AU)=m_0-m_1$ and $b(CAU)=\tfrac12(m_0-m_2)$ from Corollary 1.5).
- $V\ne0$: at the first nonzero row $i$ of $U$, $(AU)_i=0$ and $c_i\ne w$, so $V_i=-\lambda(c_i-w)U_i\ne0$.

Hence $U$, $CU$ and $V$ are independent.

**Proposition 5.15.** If $k=3$ and $m=1$, then $\dim\mathcal E_5\ge9$.

*Proof.* The six vectors of Lemma 5.13 have a triangular minor with nonzero diagonal on the six rows, and $U$, $CU$, $V$ vanish on those rows. So the nine vectors are independent. ∎

### 5.4 Conclusion

**Theorem B.** Proposition 5.2 covers $k\ge4$, and Propositions 5.9, 5.10 and 5.15 cover $k=3$ (with $3\le n\le4$ when $m\ge2$, by Lemma 5.8). The case $m=0$ cannot occur. So $\dim\mathcal E_5\ge9$. The nine-stage corollary ($D(1)$, $b_9\ne0$, $c_9=1$, $c_2\ne0$) follows as in §4.5; RK79's `Tableau.nine` already contains that argument. ∎

*Formalization note.* In Lean, Theorem B is `RK79.Direct.rooted_rank` (modules `Direct7` and `Multi7`). It uses exact scalar identities already verified in RK79 in place of the certificates T1-T9.

## 6. Polynomial certificates

Each certificate is an identity $1=\sum_kg_kf_k$ over $\mathbb Q$, which Lean checks with `linear_combination`. The generators $f_k$ are fixed up to nonzero constant factors.
- `order8_certificates.json` holds their exact normal forms and the cofactors $g_k$.
- `order8_certificates.py` rebuilds every generator from its definition and checks every identity. All eight pass.

The cofactors were found by solving for them degree by degree with exact linear algebra. Two reductions keep the statements small and remove the auxiliary variable $\eta$ used before:
- *Cramer.* If three forms $\ell_k$, linear in $(1,p,q)$, vanish at some $(1,p,q)$, then their coefficient determinant $\Delta$ vanishes, because $\Delta=\sum_k\operatorname{adj}_{1k}\ell_k$.
- *Distinct roots.* $R(z)-R(d)=(z-d)R_2(z,d)$. So $R(d)=R(z)=0$ and $d\ne z$ give $R_2(z,d)=0$.

The hypothesis $x\ne0$ is used only to cancel powers of $x$. Here $P=(4x-1)(28x^2-14x+1)$.

| Name | Used in | What the certificate excludes | Variables | Cofactor terms |
| ------ | -------- | -------------------------------------------------- | ---------- | ---------- |
| S1 | Lemma 4.6 | $P=0$, from $[v,u_A,v_A]=x^2P/508032000$, together with $E=0$, where $E$ eliminates $w$ from the two $w$-linear minors $[u,v,u_A]$ and $[v,u_C,u_A]/x$ | $x$ | 10, 3 |
| S2 | Lemma 4.9 | $P=0$, from $[v,v_C,v_A]=0$, together with $H(v)H(v_A)=0$ | $x$ | 8, 3 |
| S3 | Lemma 4.10 | $[u,u_A,v_A]=0$, $[u_C,u_A,v_A]/x=0$ and $H(u)H(u_A)=0$ together | $w,x$ | 46, 51, 19 |
| M1 | Lemma 4.17 | the three moments $\mathsf B[X^m(X-e)\varphi]$, $\tfrac12+\tfrac13pd+\tfrac14qd^2$ and $L(1)-L(e)$ all vanishing | $p,q,d,e$ | 37, 36, 33, 22, 14 |
| M2 | Prop. 4.25 | $R(d)=R_2(z,d)=0$ with $\mathfrak D(X^2(X-d)^2)=0$, for $\{f,g_0\}=\{z,1\}$ | $d,z$ | 6, 6, 5 |
| M3 | Prop. 4.25 | $R(d)=R_2(z,d)=0$ with the Cramer determinant of $\tfrac12+\tfrac13pd+\tfrac14qd^2$, $\mathfrak D(\varphi)$, $\mathfrak D(\mathsf I(Xk))$ vanishing | $d,z$ | 10, 9, 6 |
| M4 | Prop. 4.25 | the quadrature conditions $\mathsf B[X^m(X-d)(X-e)(X-r)(X-l)]=0$ ($m=1,2,3$) with $l=(2+r)/3$ and $\mathfrak D(X^2(X-d)^2)=0$ | $d,e,r$ | 19, 19, 16, 12 |
| M5 | Prop. 4.25 | the quadrature conditions with the Cramer determinant of M3 vanishing, now for $\{f,g_0\}=\{r,l\}$ | $d,e,r$ | 41, 36, 26, 12 |

S3's cofactors carry rationals of about 50 digits; the others are small. In the files, `j`, `a0` and `b0` stand for $u_C$, $u_A$ and $v_A$.

**Order 7.** `order7_certificates.json` and `order7_certificates.py` work the same way. All nine pass, together with the exact side identities quoted in §5. There are two kinds:
- *unit*: $1=\sum_kg_kf_k$, as above;
- *divisible*: the listed polynomials are multiples of $P(t)$, checked as an exact division.

Here $P_2(f,d)=(P(f)-P(d))/(f-d)$, so distinct roots $d\ne f$ of $P$ satisfy $P(d)=P_2(f,d)=0$. In the one-node branch $x=t/2$ and $w=W_t$.

| Name | Used in | Statement | Variables | Kind |
| ------ | ---------- | ------------------------------------------------ | ---------- | ---------- |
| T1 | Lemma 5.4 | $P(a)$ and $P(3a/4)$ have no common root | $a$ | unit |
| T2 | Lemma 5.4 | $P(a)$ and $(7a-6)(13a-6)$ have no common root | $a$ | unit |
| T3 | Prop. 5.9 | $D_1(d,f)=L_f(X^2(X-d)^2)\ne0$ when $P(d)=P_2(f,d)=0$ | $d,f$ | unit |
| T4 | Prop. 5.10 | $D_2(d,f)\ne0$, the determinant of $g\mapsto(L_f(g),L_f((X-d)g'))$ on $\operatorname{span}\{X^3(X-d),X^2(X-d)\}$ | $d,f$ | unit |
| T5 | Lemma 5.12 | the coefficients of $x^3P(Y)-Y(Y-t)^2P(x)+(15t^2-15t+4)(Y-x)(Y-t)(Y-W_t)$ are multiples of $P(t)$ | $t$ | divisible |
| T6 | Lemma 5.12 | $15t^2-15t+4\ne0$ at roots of $P$ | $t$ | unit |
| T7 | Lemma 5.14 | $\Delta\ne0$ at roots of $P$ | $t$ | unit |
| T8 | Lemma 5.14 | $b(V)$ and $b(CV)$, as polynomials in $t$, are multiples of $P(t)$ | $t$ | divisible |
| T9 | Lemma 5.14 | $\lambda\ne0$ at roots of $P$ | $t$ | unit |

All order-7 cofactors are small: at most 10 terms each. These certificates check the paper proof of §5; the Lean proof of Theorem B does not use them (§5.4).

`find_cofactors.py` regenerates cofactors for any changed generator list. It solves degree by degree, mod a prime and then exactly over $\mathbb Q$, and re-expands each certificate before accepting it.
