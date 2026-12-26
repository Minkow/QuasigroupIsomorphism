# Finite quasigroup isomorphism

Lean 4 proofs accompanying *Finite quasigroup isomorphism in $n^{O((\log n)^{1-\varepsilon})}$ time*, by Minyu Chen and Guoqiang Li.

## Main entry point on the development branch

[Inputs.finiteColors](Supplement/Ranking/Conclusion.lean) combines the search, array validation and the construction of joint ranks for finite color families. It assumes [four finite-group hypotheses](Supplement/Search.lean). For every positive order the results cover quasigroup isomorphism, Latin square isotopy and main-class equivalence, and group isomorphism in Cayley table form. They include a representative, source generators, a membership test and a structural record of rejection. The group results use given numberings of the Cayley tables.

The [frozen snapshot](lean/README.md) accompanying Theorem A.1 is unchanged. To check this branch offline run `python3 verify.py --sources-only`. The [replay instructions](#checking-the-development-branch) below cover both libraries.

## Operation counts

For mathematical tables, [Inputs.allOrders](Supplement/AllOrders/Conclusion.lean) gives a [common bound](Supplement/AllOrders/Threshold.lean) on the search count and the structural record length. For fixed arity bound $k$ it has the form

$$
A_k\,2^{B(\log_2 n)^{2-10^{-12}}}.
$$

[OperationBound.lean](Supplement/OperationBound.lean) identifies $B=6(8\cdot10^{15})+68+F(40)$, with $F(c)=5569+32\max(c,6)$. The proof verifies the shift $F(\max(c,6)+1)=F(c)+32$ for every $c$. For sufficiently large orders, `Inputs.range` gives the original and colored search specifications and structural records for every saving satisfying $0<16\varepsilon<25/10^{12}$. Only the fixed saving in the display above is used in the all-orders and array statements.

The proof chooses a uniform threshold by existence. Below it, [direct comparison](Supplement/AllOrders/Direct.lean) charges a predicate test and two arrays of color positions per candidate, plus the [actual compression sifts](Supplement/AllOrders/Cost.lean). Above it, the bound is inherited from the large-order search. The threshold is not computed. These proofs do not establish a bit-time bound.

## Raw arrays

[Inputs.grids](Supplement/Grids/Conclusion.lean) covers [two entry points](Supplement/Grids/Run.lean) that first check the dimensions, entries and both cancellation laws of each multiplication array. A [marker vector](Supplement/Grids/Line.lean) detects repetitions along a row or column. The exact [charge for a valid array](Supplement/Grids/Validate.lean) is $1+n+8n^2$. It counts the dimension tests, marker initialization, entry and range checks, marker tests and updates. On failure the test stops. The second array is skipped if the first fails. Colors are supplied on their specified domains.

[The contract](Supplement/Grids/Contract.lean) distinguishes three outcomes for each entry point.

| Outcome | Search | Record reader |
| --- | --- | --- |
| An array is invalid | `none` | `none` |
| Both arrays are valid and the coset is empty | `some none` | `some true` for the unique prescribed stream, `some false` for every other stream |
| Both arrays are valid and a solution exists | `some (some (a,L))` | `some false` for every stream |

Here $a$ is a representative and $L$ generates the source stabilizer. With both array checks included, the [bounds](Supplement/Grids/Cost.lean) are 21 times the displayed bound for search and 22 times for reading any stream. Both constants also cover order one. These charges count operations on arrays of natural numbers. They omit serialization and bit costs.

## Representation laws on this branch

[Inputs.concrete](Supplement/Search.lean) proves the search specification of Theorem A.1 at coefficient 40 under four explicit hypotheses. The primitive law uses the second and fourth inputs. **The projective law is proved independently of all four.**

All four inputs exclude the alternating groups $A_n$ for $n\ge5$ and [quotients](Supplement/LinearPair/Quotients.lean) of $\mathrm{SL}_n(K)$ in **every dimension** over finite fields. For the [classical models](Supplement/Residual.lean), meaning the derived groups of the full matrix groups modulo their centers, the dimension exclusions depend on the input. The first three inputs exclude every such model of dimension at least 9. The automorphism order input excludes **all classical models**. This also excludes all linear quotients because each nonabelian simple linear image [has a classical presentation](Supplement/PolarIndex/Reduction.lean). For the fourth input, write $\mu(T)$ for the least index of a proper subgroup and put $h(t)=\max(2^{40},\mu(T),\operatorname{ord}(t))$. The [additional test](Supplement/Threshold/Tests.lean) excludes any $T$ for which $|\operatorname{Aut}(T)|\le h(t)^{40}$ for some $t\in T$. Given the second input, $|T|\le h(t)^{20}$ suffices. These exclusions are invariant under abstract isomorphisms.

| Parameter | Remaining hypothesis |
| --- | --- |
| [Permutation](Supplement/Index/Residual.lean) | The order estimate below for a faithful primitive coset action of an almost simple group with socle $T$ |
| [Generation](Supplement/Residual.lean) | Two generators for $T$ |
| [Outer groups](Supplement/Residual.lean) | Solvability of $\operatorname{Out}(T)$ |
| [Automorphism order](Supplement/Threshold/Input.lean) | $\lvert\operatorname{Aut}(T)\rvert\,(\lvert D\rvert-1)\le \lvert V\rvert^{40}$ for a faithful dense $D$-linear action of a quasisimple group $G$ with $G/Z(G)=T$ and $\dim_D V\ge40$ |

The first three statements concern finite nonabelian simple groups. In the last, $D$ and $V$ are finite, and density means that the ring generated by the group contains all $D$-linear endomorphisms. This is still a conditional theorem. `Inputs.of_simple_order` accepts the purely group-theoretic alternative that every remaining simple group passes the test. `Inputs.of_linear_order` accepts the previous bound $|G|\le |V|^{19}$ and `Inputs.of_full` accepts the original four broad hypotheses on this branch.

* **Primitive law.** [SmallIndexProof.lean](Supplement/SmallIndexProof.lean) uses successive centralizers in a maximal normalized scalar field to isolate a normal quasisimple group $G$. [Threshold/Primitive.lean](Supplement/Threshold/Primitive.lean) works on a single simple submodule. The same comparison proves the index bound and gives the additive embedding. For alternating central quotients the proof constructs the permutation subquotient and recovers the [fully deleted module](Supplement/PermutationModel.lean). For a [classical group](Supplement/ClassicalPresentation.lean) it proves [perfection](Supplement/NaturalPerfect.lean) of the derived image and [descends the natural representation](Supplement/ScalarDescent.lean) from a common extension field.
* **Projective law.** [Recognition](Supplement/Recognition/Conclusion.lean) proves the numerical identification needed by the [common-coordinate construction](Supplement/RowIdentification.lean). [Realization](Supplement/Realization/Conclusion.lean) proves the automorphism statement for the specified rows. [ScalarCenter.lean](Supplement/ScalarCenter.lean) identifies its projective matrices. [ProjectiveGenerators.lean](Supplement/ProjectiveGenerators.lean) lifts the actions of individual generators, [AutomorphismClosure.lean](Supplement/AutomorphismClosure.lean) composes them, and [FormDual.lean](Supplement/FormDual.lean) removes the dual alternative for the form groups. The remaining dual action is transported to the [prime field](Supplement/PrimeDual.lean).
* **Characteristic two.** [OddLift.lean](Supplement/OddLift.lean) proves that the odd orthogonal action fixes its polar radical pointwise and induces the full symplectic group on the quotient. The primitive reduction uses the fixed line to exclude the original odd-dimensional action. [DeletedRefinement.lean](Supplement/DeletedRefinement.lean) proves the criterion for an invariant binary quadratic refinement on the fully deleted permutation module.

### Primitive permutation groups

Take a finite nonabelian simple group $T$ outside the alternating family, $\operatorname{Inn}(T)\le J\le\operatorname{Aut}(T)$ and a maximal subgroup $B$ of $J$ missing at least one inner automorphism. Put $d=[J:B]$ and $b(d)=(1+\log_2 d)\log_2 d$. The [component estimate](Supplement/Primitive/Budget.lean) asks for $\log_2 |J|\le b(d)$ if $d\ge25$, and $1+2\log_2 |J|\le b(d^2)$ if $d\le24$.

[The reduction](Supplement/Primitive/Reduction.lean) proves the original [permutation alternative](lean/Quasigroup/SimpleSize.lean) from this estimate alone. A minimal normal subgroup acts transitively. If its action is nonregular, it splits as $T^r$ for a nonabelian simple group $T$. When its point stabilizer projects onto every factor, [projections in opposite orders](Supplement/Primitive/Subdirect.lean) give $|T|^r\le n^2$. With at most three factors a [short generating set](Supplement/Primitive/Short.lean) also saves half a bit in the generator bound. When the projections are proper, a [maximal subgroup of the local image](Supplement/Primitive/Component.lean) gives $d^r\le n$ for $r$ factors and degree $n$, with equality for $r=1$. [Alternating factors](Supplement/Primitive/Alternating.lean) give the product alternative or a separate order estimate for $A_6$.

[The converse](Supplement/Primitive/Compatibility.lean) uses the action on $J/B$ in large degrees. For $5\le d\le24$ the [wreath square](Supplement/Primitive/SquarePrimitive.lean) acts primitively on two coordinates, with degree $d^2\ge25$ and order $2|J|^2$. A [simple section](Supplement/Primitive/Section.lean) excludes a large alternating product. The equivalence uses neither two-generation nor solvability of outer groups.

### Classical order and permutation degree

[LinearImage.order and ClassicalFrom.order](Supplement/Index/Classical.lean) give $d\ge25$ and $\log_2|\operatorname{Aut}(T)|\le b(d)$ for **every** faithful permutation action of a simple linear image ($n\ge5$) or a classical model ($n\ge9$). The [application](Supplement/Index/Residual.lean) restricts the coset action to the inner automorphisms. Let $q$ be the matrix field order.

For simple linear images in all dimensions, [SLImage.order](Supplement/Index/AllLinear.lean) proves the component estimate for every faithful action of $J$ containing the inner automorphisms. In the low-dimensional argument the left side uses $|J|$. When $d\le6$, the bound $|J|\le6!$ avoids any claim about an extension of this particular action to the full automorphism group.

* In [dimension two](Supplement/Index/LineDegree.lean) the translation subgroup is the additive group of the field. Every nonzero square multiplier is realized by conjugation. Take the disjoint union with a [second copy](Supplement/Index/TwoCopies.lean) whose action is twisted by a generator of the multiplicative group. Even powers act within copies and odd powers interchange them, so all nonzero translations are conjugate on the union. The fixed point count gives $q\le 2d$.
* From [dimension three](Supplement/Index/LinearDegree.lean) on, the nonidentity translations of a [single column](Supplement/Index/ColumnMoves.lean) have equal support sizes. Burnside's identity gives $d\ge q^{n-1}$. For $q=2$ and $n\ge5$, a degree below $2^n-2$ forces a [single free orbit](Supplement/Index/Stabilizers.lean) on the moving points. Indeed, a nontrivial stabilizer there would give at least $2^{n-1}-1$ distinct stabilizers by the [incidence rank bound](Supplement/Index/Incidence.lean), each occurring twice or more. [Duality](Supplement/Index/BinaryColumn.lean) now gives common support for transvections with a fixed axis. Commuting transvections force a suitable [affine offset](Supplement/Index/Offsets.lean) to lie on its axis, giving a fixed point on that support. Thus $d\ge2^n-2$ and $\log_2 d\ge n-1/4$.
* The [field twist](Supplement/Index/Implementations.lean) is determined by the image of a generator of the multiplicative group. For a fixed twist, [counting matrices](Supplement/Index/MatrixOrder.lean) with all their nonzero scalar multiples absorbs the factor $q-1$. With the two orientations this gives $|\operatorname{Aut}(T)|\le2q^{n^2}$. In dimensions two to four the [order calculation](Supplement/Index/LowCost.lean) uses the two degree ranges in the component estimate.
* For the [polar rows](Supplement/Index/PolarDegree.lean), a nonzero character trivial on a point stabilizer has at most $d$ conjugates by the [character bound](Supplement/Index/Support.lean). At an isotropic point, the paired root groups give $d\ge q^{\max(2,n-6)}$ for $n\ge7$. From dimension 9, the [stronger estimate](Supplement/FullDegree/Conclusion.lean) is $16d\ge15q^{n-3}$. Fixing vectors successively gives a [triangular exponent](Supplement/Index/Isometries.lean) for the isometry group. Accounting for the field and multiplier gives $|\operatorname{Aut}(T)|^2\le q^{n(n+1)+4}$. The [logarithmic inequalities](Supplement/Index/LogBounds.lean) then apply.
  * If some vector is nonsingular, use the [full translation group](Supplement/FullDegree/Translations.lean) including parameters in the anisotropic summand. The [scalar calculation](Supplement/FullDegree/Scalar.lean) makes each character descend to the orthogonal complement of a hyperbolic plane. [Duality](Supplement/FullDegree/Dual.lean) represents it by a vector. Its [orbit](Supplement/FullDegree/Orbit.lean) contains all nonzero vectors of the same self-pairing and quadratic value. The [count](Supplement/FullDegree/Levels.lean) uses a totally singular subspace of size at least 16 whenever available. The remaining [binary case](Supplement/FullDegree/Binary.lean) has residual dimension eight. A totally singular three-space gives at least 112 vectors off its perpendicular and a coset of size eight inside. When the level includes zero, that vector represents the trivial character in the support.
  * If every vector is singular, there is a complete hyperbolic decomposition. Count on all pairs using a [return to the pivot](Supplement/Index/Return.lean). Keep one row with the original nonzero pivot when all other entries vanish. This avoids any assumption on the scalar commutator in the symplectic case in characteristic two.
  * For $q=2$ the polar form is alternating, hence $n$ is even. At $n=10$, both counts give $d\ge120$. The field and multiplier contribute no factors. The [last hyperbolic plane](Supplement/Index/LastPlane.lean) has at most six images after fixing its perpendicular pointwise. Thus $|\operatorname{Aut}(T)|\le 3\cdot2^{53}$. The inequalities $3^{32}\le 2^{51}$ and $120^{32}\ge 2^{221}$ give the logarithmic comparison directly.

### Two generators and solvable outer groups

For $A_n$, fix letters $a,b$. The [cycles](Supplement/AlternatingGroup/Generation.lean) $(a\, b\, i)$ generate $A_n$. A cycle on the other letters, corrected by $(a\, b)$ if necessary, transports any one of these cycles to the others up to inversion. This gives [two generators](Supplement/AlternatingGroup/Pair.lean).

A [class-size comparison](Supplement/AlternatingGroup/Classes.lean) shows that an automorphism carries a three-cycle to a three-cycle except possibly in degree six, where the product of two disjoint three-cycles is also possible. Every [commutator](Supplement/AlternatingGroup/Stability.lean) still preserves the three-cycles. In their images the products of distinct generators square to one. This recovers a [common directed edge](Supplement/AlternatingGroup/Edge.lean) and hence a [permutation of the letters](Supplement/AlternatingGroup/Letters.lean). Its commutator with any other such permutation is even. Thus the [outer group](Supplement/AlternatingGroup/Outer.lean) has derived length at most two, and at most one outside degree six.

For $\mathrm{SL}_n(K)$ over a finite field, [SL.pair](Supplement/LinearPair/Generators.lean) has **no dimension restriction**. For $n\ge2$ let $P$ lift a cycle by a signed permutation, $U$ be the elementary subgroup on one edge and $D$ the diagonal with entries $a,a^{-1}$ on that edge, where $a$ generates $K^\times$. If $a^2=1$, every nonzero scalar is a sign, and $P,U(1)$ suffice. Otherwise take $D$ and $Y=U(1)P$. If $D$ and $PDP^{-1}$ act on $U$ by $\lambda$ and $\mu$, then $[D,YDY^{-1}]$ [isolates](Supplement/LinearPair/Isolate.lean) the nonzero coefficient $(\lambda-1)(1-\mu)$. [Differences of squares](Supplement/LinearPair/Squares.lean) recover all of $U$, hence also $P$. Conjugation around the cycle and [commutators along directed paths](Supplement/LinearPair/Cycle.lean) give every elementary matrix. The result passes to every quotient.

For the symplectic, unitary and orthogonal rows in dimension at least 9, [PolarPair.pair](Supplement/PolarPair/Generators.lean) proves two-generation when the projectivization is simple. A [maximal hyperbolic decomposition](Supplement/PolarPair/Maximal.lean) supplies at least four pairs with at most two anisotropic coordinates. A signed cycle acts on the pairs. In the second generator, the first two positions carry a matrix of determinant one. The [two translations](Supplement/PolarPair/Packet.lean) have pivots $F_2$ and $E_3$. If a fifth pair exists, its opposite ends enter their parameters. With four pairs the anisotropic space has dimension one or two. Use a spanning pair of nonzero vectors, repeating a vector in dimension one. Anisotropy makes [both pivot coefficients nonzero](Supplement/PolarPair/Nonzero.lean). The resulting product lowers a [three-step filtration](Supplement/PolarPair/Filtration.lean), so the square of the field order kills it, including in characteristic two.

Let $a$ generate the multiplicative group of the field. When $a^2\ne4$, the same power [recovers a rotation of trace $a$](Supplement/Rotation/Block.lean). The discrepancy in the [braid relation](Supplement/Rotation/Braid.lean) for two neighboring rotations is an elementary matrix of parameter $a(2-a)$. Conjugation [multiplies the parameter by $a$](Supplement/Rotation/Generation.lean). When $a^2=4$, use a diagonal and an elementary matrix instead. [Two sign changes](Supplement/PolarPair/SignTransport.lean) [isolate](Supplement/Rotation/Filter.lean) parameter $4$, and doubling and negation supply multiplication by $a$. Either construction gives the full special linear subgroup.

For each [visible component](Supplement/PolarPair/Values.lean), conjugation by a [mixed shear](Supplement/PolarPair/Probe.lean) at a reserved position recovers a pure short root group. The two residual directions can be [read successively](Supplement/PolarPair/Bundle.lean), since each translation preserves the subspace once its parameter has been obtained. The [long root calculation](Supplement/PolarPair/Central.lean) uses a commutator if some vector is nonsingular. Otherwise there is no residual space and removing the short roots exposes the long root. The [norm argument](Supplement/PolarPair/Norm.lean) includes the case of zero trace in characteristic two. The resulting subgroup contains the [conjugates](Supplement/PolarPair/Orbit.lean) of one [noncentral short root](Supplement/PolarPair/Witness.lean). Simplicity is used in passing to the [central quotient](Supplement/PolarPair/Simple.lean).

For a nonabelian simple image of $\mathrm{SL}_n(K)$ the [kernel is the center](Supplement/LinearQuotient/Central.lean). If a kernel element moves a line, conjugating it by [determinant-one shears](Supplement/LinearQuotient/Orbit.lean) gives transitivity on lines. All elementary matrices would then have representatives with the same displacement line, fixing that line pointwise. Their images would commute. The [faithful point action](Supplement/LinearQuotient/Faithful.lean) forces $q>3$ in dimension two, before using perfection.

In dimension two every automorphism is [directly semilinear](Supplement/ProjectiveLine/Direct.lean). A large normal $p$-subgroup in the point stabilizer [identifies the projective line](Supplement/ProjectiveLine/Match.lean). Normalize the images of infinity, zero and one. A conjugate of a nontrivial translation is affine and has no fixed affine point, hence is a translation. The induced map is additive. [Square multipliers](Supplement/ProjectiveLine/Field.lean) and differences of squares give the field automorphism. The outer group has derived length at most two.

The corresponding length is at most three for [projective linear groups](Supplement/Outer/Linear.lean) in dimension at least three and for the [classical models](Supplement/Outer/Classical.lean) in dimension at least 9. In the linear case successive commutators remove [duality](Supplement/Outer/Duality.lean), the [field automorphism](Supplement/Outer/Field.lean) and the remaining linear action modulo inner automorphisms. In the polar cases the form already realizes duality. The extra step removes the [multiplier](Supplement/Outer/Multiplier.lean). In characteristic two the error in the [quadratic refinement](Supplement/Outer/Refinement.lean) is additive and invariant. It vanishes on the singular vectors, which span the space. These proofs require no simplicity assumption on the classical quotient.

The dimension bound uses [rank-one changes](Supplement/Normalizer/Transport.lean). To prescribe pairings on at most three directions, [project](Supplement/MoveOne.lean) a representing vector off a spare hyperbolic pair perpendicular to the constraints. The pair then corrects its norm. To prove [perfection](Supplement/IsometryPerfect.lean), commute one rank-one change at a time with an arbitrary isometry. The resulting displacement has rank at most two, so a single commuting copy suffices at each step. [Induction on the product](Supplement/CommutingCopies.lean) transfers commutation modulo the second derived group.

### Alternating central quotients

[Alternating.large_deleted](Supplement/Alternating/Conclusion.lean) takes a quasisimple group $G$ with $G/Z(G)\cong A_n$, a faithful action on a finite space $V$ over $D$, and the density of its prime algebra in $\operatorname{End}_D(V)$. If $\dim_D V>35$ and $|G|>|V|^{19}$, it proves $Z(G)=1$ and constructs a permutation constituent. It assumes no small-base or classification result.

1. The [order bound](Supplement/Alternating/Size.lean) gives $n\ge84$ and $r$ with $7r+2\le n$ and $\dim_D V<\binom r2$. A [lift on seven letters](Supplement/Alternating/Lift.lean) has order three or five prime to the characteristic and admits an inverter on the same letters.
2. If two disjoint conjugates had a nonzero product of displacements, [every disjoint pair](Supplement/Alternating/Displacements.lean) in a family of size $r$ would have one. Over a splitting field, independently inverting coordinates produces [distinct joint weights](Supplement/Alternating/PairBound.lean) for all pairs, contradicting the dimension bound. This works in characteristic two.
3. The kernel acts freely on nonzero vectors. A local subgroup leaving seven letters unused fixes a nonzero displacement there, so [its projection is faithful](Supplement/Alternating/Local.lean). Comparing representatives on at most sixteen letters [proves global faithfulness](Supplement/Alternating/Splitting.lean). A [two-letter displacement](Supplement/Alternating/Edge.lean) then gives [equivariant coordinate differences](Supplement/Alternating/Differences.lean) and a [surjection from the augmentation module](Supplement/Alternating/Augmentation.lean), even when the characteristic divides $n$.

### Linear central quotients

[LinearModel.large_linear](Supplement/LinearModel/Conclusion.lean) takes the same faithfulness, density, dimension and order hypotheses. If $G/Z(G)$ is a quotient of $\mathrm{SL}_n(K)$ for a finite field $K$ and $n\ge5$, then the image of $G$ is exactly $\mathrm{SL}_D(V)$. Neither classification nor the other three group inputs occur in this proof.

1. The [central lift](Supplement/LinearModel/Lift.lean) gives a surjection onto $G$. A commuting family of additive operators of common exponent prime to the characteristic generates a [ring of size at most $|V|$](Supplement/Abelian/Periodic.lean). A [rectangular subgroup](Supplement/LinearModel/Rectangle.lean) therefore forces the defining characteristic.
2. Write $q=|K|$. If two disjoint root displacements have nonzero product, propagation forces the same for every disjoint pair of nonidentity roots. For $q>2$, signed interchanges [read independent parameters](Supplement/LinearModel/SplitBound.lean) on all pairs of $n-3$ coordinates. Two sums of diagonal operators would give $(q-1)^{\binom{n-3}{2}}\le |V|^2$. When $q=2$, [order-three blocks](Supplement/LinearModel/Binary.lean) give $2^{\binom{\lfloor n/2\rfloor}{2}}\le |V|$. Both violate the [integer margins](Supplement/LinearModel/Margins.lean).
3. The [vanishing products](Supplement/LinearModel/Parallel.lean) give the matrix-unit bracket. After [choosing the orientation](Supplement/LinearModel/Orientation.lean), the proof [constructs an additive equivalence](Supplement/LinearModel/Natural.lean) with the natural module. [Transport of scalars](Supplement/LinearModel/Transport.lean) identifies the image on the given space using only density and perfection.

### Polar central quotients

[PolarModel.large_polar](Supplement/PolarModel/Conclusion.lean) starts with a faithful dense $D$-linear action of a finite quasisimple group $G$ on a nonzero finite space $V$, with $|G|>|V|^{19}$. Suppose an isomorphism $G/Z(G)\simeq S/Z(S)$ is given, where $S$ is the derived group of a polar model over $K$ of dimension $n>35$. The proof identifies the characteristics, lifts the **given** isomorphism to $G\simeq S$ and constructs a semilinear equivalence of the actions over an isomorphism $K\simeq D$. There is no lower bound on $\dim_D V$ in this theorem.

1. Write $q=|K|$ and $m=\lfloor(n-3)/2\rfloor$. The [central scalar bound](Supplement/PolarModel/Center.lean) and the [isometry order estimate](Supplement/PolarModel/Order.lean) give $|V|^{36}<q^{(2m+4)(2m+5)}$. A [lift of the Levi subgroup](Supplement/PolarModel/Levi.lean) restricts the problem to $\mathrm{SL}_m(K)$.
2. The [integer bounds](Supplement/LinearModel/Slack.lean) start at $m=16$. On $m-3$ split coordinates two sums record the [individual parameters](Supplement/LinearModel/Point.lean) in addition to the pair parameters. A single sum records one bit per pair for $q=3,4$. For $q=2$ set $r=\lfloor m/2\rfloor$. Independent inversion of the cubic blocks reads either [one bit per pair and two per coordinate](Supplement/Toric/Independent.lean) or [two bits per pair on $r-1$ coordinates](Supplement/Toric/Common.lean). These estimates force [vanishing of the parallel products](Supplement/LinearModel/Levi.lean).
3. [Unique lifts](Supplement/PolarModel/Cover.lean) of the singular shears preserve their commutator relations. [Spare hyperbolic pairs](Supplement/PolarModel/Propagation.lean) propagate the vanishing to all totally singular supports, including dependent endpoints. The argument retains the [quadratic test](Supplement/Recognition/PolarRoot.lean) in characteristic two.
4. A [product of three displacements](Supplement/PolarModel/Entry.lean) is independent of its auxiliary planes. The [action formula](Supplement/PolarModel/Action.lean) keeps the conjugate of the shape parameter. It extends [one nonzero column](Supplement/PolarModel/Column.lean) to an additive intertwiner, which [identifies the full action](Supplement/PolarModel/Transport.lean). A [rank-one product](Supplement/PolarModel/Scalar.lean) recovers the field. The [two charts](Supplement/PolarModel/Charts.lean) then give equality even before taking projective images.

[LargeClassical.representation](Supplement/Nonalternating.lean) combines the linear and polar cases.

### Polar quotients below the module threshold

For $7\le n\le31$ the [minimum index comparison](Supplement/PolarIndex/Minimum.lean) gives $|T|\le\mu(T)^{20}$. For $9\le n\le72$ the [direct estimate](Supplement/PolarIndex/Automorphisms.lean) gives $|\operatorname{Aut}(T)|\le\mu(T)^{40}$. The [reduction](Supplement/PolarIndex/Reduction.lean) uses the first bound together with two-generation in dimensions 7 and 8, the second from 9 through 35, and the natural-module comparison from dimension 36 onward.

Below dimension 7 the [small-dimensional reduction](Supplement/LowPolar/Ends.lean) gives a linear image or a witness to $|T|\le h(t)^{20}$.

* In dimensions five and six, [two hyperbolic pairs](Supplement/LowPolar/Levi.lean) give an element of order at least $(q-1)/2$ for $q>3$. In dimension six with a nontrivial involution or identically zero norm, there are [three pairs](Supplement/LowPolar/Split.lean), so $\mu(T)\ge q^2$ for $q>3$. For the other six-dimensional models, choosing two perpendicular vectors of nonzero norm [improves the order bound](Supplement/LowPolar/Order.lean) to $16q^{19}$. The [count of vectors with prescribed norm](Supplement/LowPolar/Shell.lean) includes marked forms in characteristic two.
* In dimensions three and four, two distinct partners of the same singular vector [detect a diagonal](Supplement/LowPolar/Detect.lean) in the central quotient. This gives an [order bound over the fixed field](Supplement/LowPolar/RankOne.lean). A twisted four-dimensional model uses two pairs.
* In a plane with nontrivial involution or identically zero norm, a second partner is obtained from an [admissible coefficient](Supplement/LowPolar/Partners.lean). In the other planes the changes of an [upper triangular bilinear form](Supplement/BinaryForm/Orientation.lean) compose commutatively. Its isometry group is abelian, so the derived group cannot have a nonabelian simple quotient.

### The residual bound on automorphisms

Let $P$ be the primitive linear group, $m$ the size of its space, $G$ the normal quasisimple subgroup and $V$ one simple summand on restriction. Put $u=|V|$, $d=|D|$, $r=\dim_D V$, $T=G/Z(G)$ and $C=C_P(G)$. The section argument gives $|C|\le m^2$ and $m^{40}<|P|\le m^2|G|^2$, hence $u^{19}<|G|$. Since $G$ is perfect, [conjugation on $T$](Supplement/Threshold/Central.lean) has kernel exactly $C$. In particular $|P|\le|\operatorname{Aut}(T)|\,|C|$.

* With [one copy](Supplement/Threshold/OneCopy.lean), $u=m$, all ambient elements act as additive implementers, and $C$ injects into $D^\times$. Thus $u^{40}<|P|\le u^{r+1}$ and $u^{40}<|\operatorname{Aut}(T)|(d-1)$.
* With [at least two copies](Supplement/Threshold/Bounds.lean), $u^2\le m$. Both the implementer count and the automorphism count exceed $m^{38}\ge u^{40}$.

In each case $r\ge40$. On the [projective points](Supplement/Threshold/Degree.lean) the kernel is exactly the scalar center. Thus $\mu(T)(d-1)\le u-1$. For each $t\in T$, [multiplying powers of a lift by all nonzero scalars](Supplement/Orders/Powers.lean) gives $\operatorname{ord}(t)(d-1)\le u$. Finally $2^{40}(d-1)\le d^{40}\le u$. Consequently $h(t)(d-1)\le u$, so the intrinsic test contradicts the strict automorphism inequality. Outside the known families the fourth input is needed only if this test fails. The [resulting comparison](Supplement/Threshold/Choice.lean) then bounds the index of $G$ by $m^5$ and supplies the constituent without a second classification call.

### Compatibility with the previous order hypothesis

Two [order tests](Supplement/Orders/Criterion.lean) require no classification. Write $Z=Z(G)$ and $T=G/Z$. Density makes $Z$ scalar, so $|T|\le 2^{683}$ gives $|G|\le |D|^{684}\le |V|^{19}$. For $t\in T$, take a lift and multiply its first $\operatorname{ord}(t)$ powers, starting at the identity, by every central element. These distinct operators lie in the [algebra generated by the lift](Supplement/Orders/Powers.lean), of dimension at most $\dim_D V$ by Cayley–Hamilton. Thus $\operatorname{ord}(t)|Z|\le |V|$, including when the characteristic divides the order. Consequently $|T|\le\operatorname{ord}(t)^{19}$ also suffices.

For a nontrivial quotient of $\mathrm{SL}_n(K)$, an [elementary subgroup survives](Supplement/LinearPair/Roots.lean). A diagonal acting by the square of a primitive element then has image of order at least $(|K|-1)/2$. For $n\le4$ the matrix count gives $|T|\le |K|^{16}$, so [one of the tests applies](Supplement/Orders/SmallLinear.lean). This argument does not require the kernel to be central.

[The numerical equivalence](Supplement/RepresentationOrder.lean) identifies `RepresentationInput` with the previous linear order bound $|G|\le |V|^{19}$ on the indicated residual quotients. One direction excludes the strict order inequality. For the converse, suppose the comparison holds above that threshold. Density rules out the reducible odd orthogonal lift. Perfection then turns projective equality into equality of the extended images. Faithfulness identifies the central quotient with a classical model of dimension greater than 35, contradicting the exclusions. The new search bypasses this equivalence.

### Identification from the projective quotient

[Recognition.identify](Supplement/Recognition/Conclusion.lean) compares two of the specified classical rows in the same defining characteristic $p$, over possibly different fields and in dimensions at least 9. An isomorphism of the derived groups modulo their centers determines the family, the matrix field order and the dimension. The proof does not require simplicity or a table of group orders.

1. Consider subgroups normalizing some $p$-subgroup of order greater than two. [Lifting through the center](Supplement/Recognition/Local.lean) and taking fixed vectors gives a nonzero invariant subspace. In the polar case one obtains a [totally singular subspace](Supplement/Recognition/LocalSpace.lean). The strict cutoff excludes a [single symmetry](Supplement/Recognition/Radical.lean) in characteristic two.
2. [Ordinary points and hyperplanes](Supplement/Recognition/LinearLeast.lean) give the minimum index in the linear case. For a form, [singular point stabilizers](Supplement/Recognition/PolarLeast.lean) are the unique class attaining the minimum. For a preserved totally singular $r$-space with $r>1$, fix a $j$-space in it pointwise. The ambient stabilizer can [move the next vector](Supplement/Recognition/ExtensionOrbit.lean) to every singular extension. The restricted orbit has size at most $q^r-q^j$. Comparing the orbits gives a [factor](Supplement/Recognition/IndexStep.lean) of at least $q^{n-r-j-1}$ in the relative index. After the first vector, use $j=1$ for $r=2$ and $j=1,2$ otherwise. These factors give [at least $q^r$](Supplement/Recognition/FrameCounts.lean) since $n\ge9$ and $2r\le n$. The first restricted orbit misses zero, so the comparison with the point index is strict even for $n=10$, $r=5$.
3. Double transitivity separates the linear case. Its [point count](Supplement/Recognition/LinearCount.lean) determines both parameters. In a polar action, [common perpendiculars](Supplement/Recognition/Incidence.lean) determine which orbit consists of perpendicular pairs. [Section sizes](Supplement/Recognition/Width.lean) and the [number of nonperpendicular points](Supplement/Recognition/Opposite.lean) then determine the field order and dimension. A [clique span](Supplement/Recognition/Cliques.lean) is totally singular for the quadratic refinement, which distinguishes the two even orthogonal signs.

### Realizing the prescribed automorphism

[Realization.generators](Supplement/Realization/Conclusion.lean) proves the [matrix generator criterion](Supplement/AutomorphismGenerators.lean) in every listed row of dimension at least 9. It works for the derived group modulo its center without a simplicity assumption. The resulting [projective law](Supplement/Realization/Conclusion.lean) has exactly the type of the [frozen statement](lean/Quasigroup/JointNaturalActions.lean) in three independent universes.

An automorphism transports the minimum-index action. In the [linear case](Supplement/Realization/LinearCase.lean) a point may go to a hyperplane. The proof factors off a [linear inverse transpose](Supplement/Realization/InverseTranspose.lean) in that case. On a projective line, fixing the lift of one endpoint and the direction of a sum determines the other lift. [Triangles](Supplement/Realization/Triangle.lean) and [common neighbours](Supplement/Realization/Consistency.lean) make these choices consistent, and [one field automorphism](Supplement/Realization/Twist.lean) works on all directions. In dimensions three and four a fresh direction outside four given vectors need not exist. When their span has dimension at least three the ordinary case uses independent triples directly. At the boundary $n=4$, graphs of maps from a plane to a complement give $q^4$ translates, strictly more than the number of points since the latter omit the zero vector.

In the polar case a [four-dimensional span](Supplement/Realization/Cone.lean) needs special care. If every singular vector in the span is perpendicular to it, all the required joins are available there. Otherwise the radical has dimension at most two, leaving room for a perpendicular hyperbolic pair. Only singular vectors have been lifted at this stage. [Connectivity at pairing one](Supplement/Realization/Level.lean) determines the transformed pairing with each singular vector up to one scalar. Since singular vectors span and separate points, these equations [extend the lift](Supplement/Realization/Extension.lean) uniquely to the whole module. Agreement on the singular directions then suffices for [agreement modulo scalars](Supplement/Realization/Spanning.lean).

### Bounding the index after the family comparison

Let $m=|V|$ and $|P|>m^{40}$. [Successive centralizers](Supplement/SmallIndexProof.lean) give a [normal quasisimple subgroup](Supplement/Normalizer/LargeSection.lean) $R$ with $|C_P(R)|\le m^2$ and $|P|\le m^2|R|^2$. On a [single simple summand](Supplement/Normalizer/Restriction.lean) $U$ of the restriction, each ambient conjugation has an additive implementer. Equal implementers determine the same coset of $C_P(R)$. No compatible choice of implementers is assumed.

Over the endomorphism field $D$, put $t=\dim_D U$. [Separating the field twist](Supplement/Normalizer/Implementers.lean) gives at most $|U|^{t+1}$ implementers. The [multiplicity argument](Supplement/Threshold/Bounds.lean) gives $t\ge40$. Together with $|R|>|U|^{19}$ this supplies the hypotheses of the family comparison.

In either remaining case the linear implementers number at most $|U|^2|R|$.

* On a [permutation quotient](Supplement/Normalizer/DeletedCycle.lean), the square of a full cycle acts with two cyclic generators given by adjacent differences. A linear implementer is determined by the conjugate of this element and its values on the two vectors.
* For a [natural representation](Supplement/Normalizer/Descent.lean), transport of scalars makes the pulled-back implementers linear over the matrix field. The special linear case uses the determinant. For the form groups [one covector](Supplement/Normalizer/FormLabel.lean) determines the invariant pairing and any invariant quadratic refinement. Modulo the derived group, all small generators can be represented on [two fixed hyperbolic planes](Supplement/Normalizer/TwoPlanes.lean). The [displacement count](Supplement/Normalizer/Support.lean) bounds the [index of the derived group](Supplement/Normalizer/Abelianization.lean) by $|U|$.

Restoring the field twist and the centralizer gives $|P|\le m^2|U|^3|R|\le m^5|R|$. This bypasses the former general inequality comparing outer automorphism orders with proper subgroup indices. Section 8 uses the separate outer-group result above.

## Additional colors

[Inputs.colored](Supplement/Colors/Conclusion.lean) treats any fixed upper bound on the arity of the input color tables. It uses the same four hypotheses and the same operation-count exponent as `Inputs.concrete`. The threshold may depend on the arity bound. [Specification](Supplement/Colors/Specification.lean) gives rejection, a representative, generators of the full source stabilizer and a membership test, all in terms of the original color values.

The two inputs use [joint ranks](Supplement/Colors/Ranks.lean). The search [filters each successful leaf](Supplement/Colors/Search.lean) before taking the union. The proof retains the point-action data of that leaf. For Latin squares the [normalized query](Supplement/Colors/TaggedQuery.lean) pulls the action on tagged points back along the source lift. The target origin changes the target coloring. The [ordinary count](Supplement/Colors/Price.lean) and [tagged count](Supplement/Colors/TaggedPrice.lean) include rejected comparisons, color positions and the final compression.

### Finite color families

For a finite list of $t$ table indices covering the family, give each component a decidable equality test. The [comparison](Supplement/Ranking/Components.lean) inspects the list until a mismatch. The list can be empty or contain repetitions. Fix a common numbering of the two copies of the position set. Each color is assigned its [first occurrence](Supplement/Ranking/First.lean) in this order. The [stored vector](Supplement/Ranking/Joint.lean) gives exactly the two rank maps used in the search.

For $N$ slots across the two copies, [preprocessing](Supplement/Ranking/Vector.lean) costs at most $N^2(t+1)$ slot probes and component tests combined. With at most $3n$ points, $N$ is at most $2(k+1)3^k n^k$. The [bound for all orders](Supplement/Ranking/Price.lean) absorbs this polynomial into a factor depending on $k$ and $t$. The [search and record reader](Supplement/Ranking/Service.lean) each pay once on valid arrays, including when the search tries the entire tagged menu. Neither charges for constructing the slot order or implementing a component test in bits.

## Structural rejection records

[Inputs.certified](Supplement/Trace/Conclusion.lean) also gives a binary record and a reader for each of the searches above. The reader [reconstructs the outer script](Supplement/Trace/Script.lean), checks every branch in order and runs its own [terminal color tests](Supplement/Trace/Colored.lean). For Latin squares the reader [checks the entire menu](Supplement/Trace/Latin.lean). It accepts a stream exactly when the answer is empty and the stream equals the prescribed record. A decoding failure for either array is a [separate outcome](Supplement/Trace/Certificate.lean). Failure of a particular stream gives no conclusion about isomorphism.

A tree with $N$ nodes and $L$ leaves uses [exactly $2N+L-1$ bits](Supplement/Trace/Length.lean). The length bound for the whole menu uses the same exponent as the search count. The reader recomputes the local instructions. The record omits the internal steps of group operations. There is no claim here of a polynomial certificate or of a bound on the bit time to verify a record.

The supplement leaves the frozen library intact. The paper's bit-time analysis, including rank construction, group operations and verification of full computation transcripts, remains outside this development.

## Verification counts

[Inputs.withVerificationCounts](Supplement/Verification/Conclusion.lean) adds a bound of twice the displayed count bound for the [four metered readers](Supplement/Verification/Read.lean). It holds on every binary input, including truncated streams and strings with trailing data. On success the charge equals the specified full charge. The reader inspects each required tag, records the reports of the instructions it reaches, and performs terminal tests where required. [The ledger identity](Supplement/Verification/Ledger.lean) relates these reports to the search count. This theorem begins at mathematical tables. The array checks are added in `Inputs.grids`. The finite-family result also counts the joint rank comparisons. Implementing the abstract group operations in bits remains outside all three bounds.

For $n,h>0$, [IntegerCut](Supplement/Verification/IntegerCut.lean) also proves that the integer $z$ for exponent $1/h$ is characterized by $z^h \le \lfloor\log_2 n\rfloor < (z+1)^h$. The theorem specializes this to $h=10^{12}$.

## Finite groups

[Inputs.groups](Supplement/Cayley/Conclusion.lean) permits arbitrary and independent numberings of the two Cayley tables. [Readback](Supplement/Cayley/Readback.lean) returns a multiplicative equivalence and automorphisms of the original source group. Encoding them again recovers the returned permutation and generator list in the original order. With extra colors the list generates precisely the color-preserving subgroup. The bound counts the underlying table search.

## Checking the development branch

From the root of a clean checkout with Git, elan and Python 3.9 or later run

```sh
python3 verify.py --sources-only
elan toolchain install "$(cat lean-toolchain)"
python3 verify.py --fresh --fetch
```

The first command checks the [frozen](lean/SOURCE.sha256) and [supplement](SUPPLEMENT.sha256) manifests offline. The last command builds both libraries and replays the proofs. For an incremental build and replay run `python3 verify.py`. The source inventory is checked again after replay. The checker compares the total number of declarations in the audit with the number replayed plus the skipped compiler declarations. Logs are under `.lake/checks/`.

After building, inspect the assumptions and result directly with

```sh
lake env lean --stdin <<'LEAN'
import Supplement
#print QIso.Supplement.Inputs
#print QIso.Supplement.PairInput
#print QIso.Supplement.SchreierInput
#check QIso.Supplement.AltAction.pair
#check QIso.Supplement.AltAction.series
#print QIso.Supplement.LinearOrderInput
#check QIso.Supplement.order_iff_representation
#print QIso.Supplement.RepresentationInput
#check QIso.Supplement.LinearModel.large_linear
#print axioms QIso.Supplement.LinearModel.large_linear
#check QIso.Supplement.PolarModel.large_polar
#print axioms QIso.Supplement.PolarModel.large_polar
#check QIso.Supplement.LargeClassical.representation
#check QIso.Supplement.SL.pair
#check QIso.Supplement.SL.kernel
#check QIso.Supplement.SLImage.order
#check QIso.Supplement.SLImage.solvable
#check QIso.Supplement.ProjectiveLine.direct
#check QIso.Supplement.Index.line_lower
#check QIso.Supplement.Index.Linear.projective_lower
#check QIso.Supplement.Outer.line_series
#check QIso.Supplement.SLImage.pair
#check QIso.Supplement.SLImage.split
#check QIso.Supplement.PolarIndex.medium
#check QIso.Supplement.PolarIndex.direct
#check QIso.Supplement.FullDegree.gain
#check QIso.Supplement.ClassicalFrom.reduce
#check QIso.Supplement.primitive_of_automorphisms
#check QIso.Supplement.Threshold.height_bound
#check QIso.Supplement.Inputs.of_simple_order
#check QIso.Supplement.Orders.projective_element
#check QIso.Supplement.OrderTest.bound
#check QIso.Supplement.PolarPair.pair
#check QIso.Supplement.LargeClassical.pair
#check QIso.Supplement.Outer.classical_series
#check QIso.Supplement.Recognition.identify
#print axioms QIso.Supplement.recognize_rows
#check QIso.Supplement.Realization.generators
#check QIso.Supplement.projective_law
#print axioms QIso.Supplement.projective_law
#check QIso.Supplement.Inputs.finiteColors
#print axioms QIso.Supplement.Inputs.finiteColors
LEAN
```

The combined verifier checks library revisions, the original search path and the transitive axioms of every declaration. The [dependency check](checks/CombinedAxioms.lean) checks the four input fields and the use of the primitive reduction, normalizer, identification and automorphism proofs in the final theorem. It independently checks the types of `ClassicalFrom.order`, `FullDegree.gain`, `ClassicalFrom.solvable`, `ClassicalFrom.reduce`, `PolarIndex.medium`, `PolarIndex.direct`, `primitive_of_automorphisms`, `Inputs.of_simple_order`, `Inputs.of_linear_order`, `Threshold.Test`, `OrderInput.full`, `OrderInput.of_full`, `LinearImage.order`, `SLImage.order`, `SLImage.solvable`, `SL.kernel`, `ProjectiveLine.direct`, `Outer.line_series`, `Index.line_lower`, `Index.Linear.projective_lower`, `Index.Linear.projective_degree`, `LargeClassical.order`, `ComponentInput.full`, `ComponentInput.of_full`, `SL.pair`, `SLImage.pair`, `SLImage.split`, `Orders.projective_element`, `OrderTest.bound`, `LinearImage.model`, `PolarPair.pair`, `LargeClassical.pair`, `AltAction.pair`, `AltAction.series`, `AltAction.series_short`, `Outer.classical_series`, `Outer.ordinary_series`, `order_iff_representation`, `Alternating.large_deleted`, `LinearModel.large_linear`, `PolarModel.large_polar`, `LargeClassical.representation`, `NonalternatingInput.restrict`, `recognize_rows`, `matrix_automorphisms` and `projective_law`. It follows the four reductions through `Inputs.laws` and `Inputs.finiteColors`, excludes all four inputs from the classical order, generation, alternating, linear and polar representation, classical outer-group and projective proofs and excludes the earlier broad representation hypotheses from the two classification calls. It checks that the search uses only the forward implication from the linear order bound and invokes both order tests and the all-rank generation theorem. It also traces six search results, the colored searches, structural and metered readers, array entry points and rank construction. In the finite-family version it checks that the engines using stored labels avoid the abstract comparison and do not rebuild the vector. It checks that the readers reach the instrumented program and avoid the final answer and record generators. For the metered versions it also rules out computing the full traversal to obtain a charge. It inspects static references and stops at theorems when checking these definitions. The verifier reuses the original kernel checker to replay both libraries over the external imports. A kernel pass verifies conditional proofs. It cannot discharge hypotheses in their types.

## Frozen snapshot

**Theorem A.1.** Given the five group-theoretic hypotheses below, the search computes the full isomorphism coset of two uncolored quasigroup tables of the same sufficiently large order. It rejects exactly when no isomorphism exists. The proof also bounds the specified calls, scans and sifts and covers the two tagged Latin square problems.

### Reading the frozen proof

Start with [RebuiltConclusion.lean](lean/Quasigroup/RebuiltConclusion.lean). The definition `Specification` states what is returned and what is counted. The theorem `eventually_checked` chooses a threshold independent of the input tables. Its specialization `concrete` uses $\varepsilon=10^{-12}$ for the [operation count](lean/Quasigroup/RebuiltPrice.lean).

The argument takes [KnownBoard.Laws](lean/Quasigroup/KnownBoardWindow.lean) as an explicit parameter. Section 8 of the paper uses a [primitive permutation bound](lean/Quasigroup/SimpleSize.lean), [two-generation](lean/Quasigroup/SocleAut.lean) and [solvability of outer automorphism groups](lean/Quasigroup/OuterAction.lean). Section 9 proves the [primitive linear](lean/Quasigroup/JointPrimitiveLaw.lean) and [projective](lean/Quasigroup/JointNaturalActions.lean) statements. All five remain hypotheses of the Lean theorem in this snapshot.

The deterministic bit-time bound in Theorem 1.1 uses a separately chosen exponent. Additional colors and rejection transcripts lie outside the frozen statement. The development branch covers colors and structural records as described above. The paper gives the bit analysis for full computation transcripts.

### Reproducing the frozen snapshot

For an offline check of the proof inputs and imports, run the following from the repository root with Python 3.9 or later.

```sh
python3 lean/verify.py --sources-only
```

For a fresh build and kernel replay, use Git and elan in a clean checkout.

```sh
cd lean
elan toolchain install "$(cat lean-toolchain)"
python3 verify.py --fresh --fetch
```

The [reproduction guide](lean/README.md) explains the pinned dependencies, the separate checks and the trust boundary. Lean 4.24.0 replays 59,564 logical declarations from 4,754 modules over the imported libraries. The expected final kernel line is `KERNEL PASS 59564 declarations`.

The [proof input manifest](lean/SOURCE.sha256) has SHA-256 digest `ecd901d72fde1fd1d8b4842ebd6d9bfa2c07a369ef0fd882ee2d91fd86e01142`. The files under `lean/` match the separately distributed archive `qiso-lean-ecd901d72fde1fd1.zip`.
