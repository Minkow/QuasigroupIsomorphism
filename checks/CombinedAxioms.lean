import Quasigroup
import Supplement
import Lean

/-!
Check every project declaration transitively, including private and
generated names. Hypotheses of a theorem do not count as axioms.
-/
open Lean Elab Command

/- Check the types of the four fields independently of the proof traversal. -/
section
open QIso QIso.Supplement
universe u v w
example (p : ℕ) [Fact p.Prime] : Tensor.Problem.NaturalAction.ProjectiveLaw.{u,v,w} p :=
  projective_law p
example (p : ℕ) [Fact p.Prime] : MatrixAutomorphismInput.{v} p := matrix_automorphisms p
example (p : ℕ) [Fact p.Prime] : RowIdentification.{v,w} p := recognize_rows p
example (size : Factors.PrimitiveSize.{v}) (two : Factors.PairGeneration.{v})
    (out : Factors.Schreier.{v}) (rest : ∀ p : ℕ, [Fact p.Prime] → NonalternatingInput.{v} p) :
    Inputs.{v} := Inputs.of_full size two out rest
example (a : ComponentInput.{v}) : Factors.PrimitiveSize.{v} := a.full
example (a : Factors.PrimitiveSize.{v}) : ComponentInput.{v} := ComponentInput.of_full a
example : ComponentInput.{v} ↔ Factors.PrimitiveSize.{v} := component_iff_primitive
example (size : Factors.PrimitiveSize.{v}) : OrderInput.{v} := OrderInput.of_full size
example (a : OrderInput.{v}) : Factors.PrimitiveSize.{v} := a.full
example : OrderInput.{v} ↔ Factors.PrimitiveSize.{v} := order_iff_primitive
example {T X : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Finite X]
    (l : SLImage T) (na : Diagonal.Nonabelian T)
    (J : Subgroup (MulAut T)) (h : Primitive.ContainsInner J)
    (ρ : J →* Equiv.Perm X) (k : Function.Injective ρ) :
    Primitive.ComponentCost (Nat.card X) (Factors.bits J) := l.order na J h ρ k
example {T : Type v} [Group T] [IsSimpleGroup T] (l : SLImage T) (na : Diagonal.Nonabelian T) :
    IsSolvable (Factors.Out T) := l.solvable na
example {T K : Type v} [Group T] [IsSimpleGroup T] [Field K] [Finite K]
    {N : Type} [Fintype N] [DecidableEq N] (na : Diagonal.Nonabelian T)
    (π : Matrix.SpecialLinearGroup N K →* T) (onto : Function.Surjective π) :
    π.ker = Subgroup.center (Matrix.SpecialLinearGroup N K) := SL.kernel na onto
example {K V X : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Finite X] (dim : Module.finrank K V = 2) (large : 3 < Nat.card K)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ≤ 2 * Nat.card X := Index.line_lower dim large π faith
example {K V X : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Finite X] (hi : 2 < Module.finrank K V)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ^ (Module.finrank K V - 1) ≤ Nat.card X := Index.Linear.projective_lower hi π faith
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (dim : Module.finrank K V = 2) (large : 3 < Nat.card K) (a : Realization.LinearAut K V) :
    Outer.Direct (Recognition.Special K V).subtype a := ProjectiveLine.direct dim large a
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (dim : Module.finrank K V = 2) (large : 3 < Nat.card K) :
    derivedSeries (Factors.Out (Realization.LinearQuotient K V)) 2 = ⊥ :=
  Outer.line_series dim large
example {T X : Type v} [Group T] [Finite X] (c : LargeClassical T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut T) ≤ Primitive.budget (Nat.card X) :=
  c.order ρ k
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} (hi : 9 ≤ Module.finrank K V) {X : Type u} [Finite X]
    (ρ : Projectivization (fullGroup O) →* Equiv.Perm X) (k : Function.Injective ρ) :
    15 * Nat.card K ^ (Module.finrank K V - 3) ≤ 16 * Nat.card X :=
  FullDegree.gain hi ρ k
example {T X : Type v} [Group T] [Finite X] (c : ClassicalFrom 9 T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut T) ≤ Primitive.budget (Nat.card X) :=
  c.order ρ k
example {T : Type v} [Group T] (h : ClassicalFrom 9 T) :
    IsSolvable (Factors.Out T) := h.solvable
example {T K V : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {J : Subgroup (V ≃ₗ[K] V)}
    (h : Module.finrank K V ≤ 6) (e : T ≃* Projectivization J)
    (c : Classical K V J) (na : Diagonal.Nonabelian T) :
    SLImage T ∨ Threshold.Square T := LowPolar.low e c h na
example (rest : SimpleOrderInput.{v}) (T : Type v) [Group T] [Finite T] [IsSimpleGroup T] :
    Diagonal.Nonabelian T → (∀ n, ¬ Factors.Alternating T n) → ¬ ClassicalFrom 0 T →
      Threshold.Test T := rest T
example {T : Type v} [Group T] [IsSimpleGroup T] (h : SLImage T) (na : Diagonal.Nonabelian T) :
    ClassicalFrom 0 T := h.classical na
example {T : Type v} [Group T] [Finite T] [IsSimpleGroup T] (h : ClassicalFrom 0 T)
    (two : Factors.PairGeneration.{v}) (na : Diagonal.Nonabelian T) :
    SLImage T ∨ LargeClassical T ∨ Threshold.Test T := h.reduce two na
example {T K V : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {O : Polar.Model K V}
    (h : 7 ≤ Module.finrank K V) (d : Module.finrank K V ≤ 31)
    (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card T ≤ Overlap.leastIndex T ^ 20 := PolarIndex.medium h d e
example {T K V : Type v} [Group T] [Finite T] [IsSimpleGroup T] [Field K] [Finite K]
    [AddCommGroup V] [Module K V] [Finite V] {O : Polar.Model K V}
    (h : 9 ≤ Module.finrank K V) (d : Module.finrank K V ≤ 72)
    (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card (MulAut T) ≤ Overlap.leastIndex T ^ 40 := PolarIndex.direct h d e
example {T X : Type v} [Group T] [IsSimpleGroup T] [Finite X]
    (l : LinearImage T) (na : Diagonal.Nonabelian T)
    (ρ : T →* Equiv.Perm X) (k : Function.Injective ρ) :
    25 ≤ Nat.card X ∧ Factors.bits (MulAut T) ≤ Primitive.budget (Nat.card X) :=
  l.order na ρ k
example {K V X : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    [Finite X] (hi : 4 < Module.finrank K V)
    (π : Realization.LinearQuotient K V →* Equiv.Perm X) (faith : Function.Injective π) :
    Nat.card K ^ (Module.finrank K V - 1) ≤ Nat.card X ∧
    (Nat.card K = 2 → 2*(2^(Module.finrank K V-1)-1) ≤ Nat.card X) :=
  Index.Linear.projective_degree hi π faith
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (hi : 2 < Module.finrank K V) :
    derivedSeries (Factors.Out (Realization.LinearQuotient K V)) 3 = ⊥ := Outer.ordinary_series hi
example (a : SchreierInput.{v}) (G : Type v) [Group G] [Finite G] [IsSimpleGroup G] :
    Diagonal.Nonabelian G → (∀ n, ¬ Factors.Alternating G n) → ¬ SLImage G →
    ¬ ClassicalFrom 9 G → IsSolvable (Factors.Out G) := a G
example (a : OrderInput.{v}) (T : Type v) [Group T] [Finite T] [IsSimpleGroup T] :
    Diagonal.Nonabelian T → (∀ l, ¬ Factors.Alternating T l) → ¬ SLImage T → ¬ ClassicalFrom 9 T →
      ∀ (J : Subgroup (MulAut T)) (h : Primitive.ContainsInner J) (B : Subgroup J), IsCoatom B →
        ¬ (Primitive.inside h).range ≤ B → Primitive.ComponentCost B.index (Factors.bits J) := a T
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : ∀ p : ℕ, [Fact p.Prime] → RepresentationInput.{v} p) :
    Inputs.{v} := Inputs.of_representation size two out rest
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : ∀ p : ℕ, [Fact p.Prime] → LinearOrderInput.{v} p) :
    Inputs.{v} := Inputs.of_linear_order size two out rest
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : SimpleOrderInput.{v}) :
    Inputs.{v} := Inputs.of_simple_order size two out rest
example (size : OrderInput.{v}) (two : PairInput.{v}) (out : SchreierInput.{v})
    (rest : ∀ p : ℕ, [Fact p.Prime] → AutOrderInput.{v} p) :
    Inputs.{v} := ⟨size,two,out,rest⟩
example (p : ℕ) [Fact p.Prime] (two : Factors.PairGeneration.{v}) (rest : AutOrderInput.{v} p) :
    Tensor.Problem.NaturalAction.PrimitiveLaw.{u,v,w} p 40 := primitive_of_automorphisms p two rest
example {T : Type v} [Group T] [Nontrivial T] :
    Threshold.Test T ↔ ∃ t : T, Nat.card (MulAut T) ≤
      (max (2^40) (max (Overlap.leastIndex T) (orderOf t))) ^ 40 := Iff.rfl
example (p : ℕ) : LinearOrderInput.{v} p ↔ RepresentationInput.{v} p := order_iff_representation p
example {N : Type} [Fintype N] [DecidableEq N] {K : Type v} [Field K] [Finite K]
    : ∃ x y : Matrix.SpecialLinearGroup N K, Subgroup.closure {x,y} = ⊤ := SL.pair
example {T : Type v} [Group T] (h : SLImage T) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := h.pair
example {T : Type v} [Group T] [Finite T] [Nontrivial T] (h : SLImage T) :
    LinearImage T ∨ OrderTest T := h.split
example {G D V : Type v} [Group G] [Field D] [Finite D]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (t : G ⧸ Subgroup.center G) :
    orderOf t * Nat.card (Subgroup.center G) ≤ Nat.card V :=
  Orders.projective_element faith lin d t
example {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V)
    (test : OrderTest (G ⧸ Subgroup.center G)) : Nat.card G ≤ Nat.card V ^ 19 :=
  test.bound faith lin d dim
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    (h : 5 ≤ Module.finrank K V) :
    ∃ x y : Projectivization (⊤ : Subgroup (V ≃ₗ[K] V)), Subgroup.closure {x,y} = ⊤ :=
  (LinearImage.model h).pair
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {O : Polar.Model K V} [IsSimpleGroup (Projectivization (fullGroup O))]
    (h : 9 ≤ Module.finrank K V) :
    ∃ x y : Projectivization (fullGroup O), Subgroup.closure {x,y} = ⊤ := PolarPair.pair h
example {G : Type v} [Group G] [IsSimpleGroup G] (l : ClassicalFrom 9 G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := l.pair
example {G : Type v} [Group G] [IsSimpleGroup G] (l : LargeClassical G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := l.pair
example (p : PairInput.{v}) (G : Type v) [Group G] [Finite G] [IsSimpleGroup G] :
    Diagonal.Nonabelian G → (∀ n, ¬ Factors.Alternating G n) →
      ¬ SLImage G → ¬ ClassicalFrom 9 G → ∃ x y : G, Subgroup.closure {x,y} = ⊤ := p G
example (a : PairInput.{v}) : Factors.PairGeneration.{v} := a.full
example (a : SchreierInput.{v}) : Factors.Schreier.{v} := a.full
example {I : Type u} [Fintype I] [DecidableEq I] (h : 5 ≤ Fintype.card I) :
    ∃ x y : alternatingGroup I, Subgroup.closure {x,y} = ⊤ := AltAction.pair h
example {I : Type u} [Fintype I] [DecidableEq I] (h : 5 ≤ Fintype.card I) :
    derivedSeries (Factors.Out (alternatingGroup I)) 2 = ⊥ := AltAction.series h
example {I : Type u} [Fintype I] [DecidableEq I] (h : 5 ≤ Fintype.card I)
    (ne : Fintype.card I ≠ 6) :
    derivedSeries (Factors.Out (alternatingGroup I)) 1 = ⊥ := AltAction.series_short h ne
example {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]
    {J : Subgroup (V ≃ₗ[K] V)} (r : QIso.Supplement.Classical K V J)
    (hi : 9 ≤ Module.finrank K V) :
    derivedSeries (Factors.Out (Projectivization J)) 3 = ⊥ := Outer.classical_series r hi
example (p : ℕ) [Fact p.Prime] (two : Factors.PairGeneration.{v}) (rest : RepresentationInput.{v} p) :
    SmallIndexBound.{v} p := small_index p two rest
example (p : ℕ) (old : NonalternatingInput.{v} p) : RepresentationInput.{v} p := old.restrict
example (p : ℕ) (rest : LinearOrderInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V)
    (alt : ∀ l, ¬ Factors.Alternating (G ⧸ Subgroup.center G) l)
    (src : ¬ SLImage (G ⧸ Subgroup.center G))
    (large : ¬ LargeClassical (G ⧸ Subgroup.center G))
    (test : ¬ OrderTest (G ⧸ Subgroup.center G)) : Nat.card G ≤ Nat.card V ^ 19 :=
  rest G D V ρ q faith lin d dim alt src large test
example (p : ℕ) (rest : AutOrderInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 40 ≤ Module.finrank D V)
    (alt : ∀ l, ¬ Factors.Alternating (G ⧸ Subgroup.center G) l)
    (large : ¬ ClassicalFrom 0 (G ⧸ Subgroup.center G))
    (test : letI := q.simple; ¬ Threshold.Test (G ⧸ Subgroup.center G)) :
    Nat.card (MulAut (G ⧸ Subgroup.center G)) * Nat.card Dˣ ≤ Nat.card V ^ 40 :=
  rest G D V ρ q faith lin d dim alt large test
example (p : ℕ) (rest : RepresentationInput.{v} p)
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (alt : ∀ l, ¬ Factors.Alternating (G ⧸ Subgroup.center G) l)
    (src : ¬ LinearImage (G ⧸ Subgroup.center G))
    (large : ¬ LargeClassical (G ⧸ Subgroup.center G)) : ExtendedNatural p D ρ lin :=
  rest G D V ρ q faith lin d dim order alt src large
example (p : ℕ) [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    {K W : Type v} [Field K] [Finite K] [AddCommGroup W] [Module K W] [Finite W]
    {O : Polar.Model K W} (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (hi : 35 < Module.finrank K W) (big : Nat.card V ^ 19 < Nat.card G)
    (a : (G ⧸ Subgroup.center G) ≃* Projectivization (fullGroup O)) :
    CharP K p ∧ ∃ (f : G ≃* Recognition.Derived O) (e : W ≃+ V) (σ : K ≃+* D),
      (∀ g, a (QuotientGroup.mk' (Subgroup.center G) g) = PolarModel.project O (f g)) ∧
      (∀ g x, e ((f g).val x) = ρ g (e x)) ∧ ∀ c x, e (c • x) = σ c • e x :=
  PolarModel.large_polar p q faith lin d hi big a
example (p : ℕ) [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (c : LargeClassical (G ⧸ Subgroup.center G)) : ExtendedNatural p D ρ lin :=
  c.representation q faith lin d dim order
example (p : ℕ) [Fact p.Prime]
    {G D V : Type v} [Group G] [Finite G] [Field D] [Finite D] [CharP D p]
    [AddCommGroup V] [Module D V] [Finite V] [Nontrivial V] {ρ : G →* AddAut V}
    (q : Moving.Quasi G) (faith : Function.Injective ρ)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    (src : LinearImage (G ⧸ Subgroup.center G)) :
    (LinearModel.linear ρ lin).range = LinearEquiv.det.ker :=
  LinearModel.large_linear p q faith lin d dim order src
example (p : ℕ) (base : SmallBaseInput.{v} p) : NonalternatingInput.{v} p := base.restrict
example {G D V : Type v} [Group G] [Field D] [Finite D] [AddCommGroup V] [Module D V]
    [Finite V] [Nontrivial V] {ρ : G →* AddAut V} (q : Moving.Quasi G)
    (faith : Function.Injective ρ) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (d : Dense ρ D) (dim : 35 < Module.finrank D V) (order : Nat.card V ^ 19 < Nat.card G)
    {l : ℕ} (a : Factors.Alternating (G ⧸ Subgroup.center G) l) :
    Subgroup.center G = ⊥ ∧ PermutationConstituent D ρ :=
  Alternating.large_deleted q faith lin d dim order a
end

/-- A dependency check on elaborated declarations. For a result we
follow its type and proof. For a search or reader we follow references
in values and stop at theorems, just as in the frozen axis check.
These are static references, including implicit arguments. -/
private def references (items : Std.HashMap Name ConstantInfo)
    (start : Name) (proofs : Bool) : NameSet := Id.run do
  let mut todo := #[start]
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    let some decl := items[n]? | continue
    seen := seen.insert n
    let deps := if proofs then decl.getUsedConstantsAsSet else
      match decl with
      | .thmInfo _ => ({} : NameSet)
      | _ => match decl.value? true with
        | none => {}
        | some v => v.getUsedConstantsAsSet
    for m in deps do
      if items.contains m && !seen.contains m then todo := todo.push m
  return seen

private def paths (items : Std.HashMap Name ConstantInfo) : CommandElabM Unit := do
  let inspect (name : Name) (full : Bool) (need ban : List Name) : CommandElabM Unit := do
    let deps := references items name full
    for ref in need do
      unless deps.contains ref do throwError "{name} has lost the reference to {ref}"
    for ref in ban do
      if deps.contains ref then throwError "{name} refers to {ref}"
    IO.println s!"PATH {name} {deps.toList.length}"
  let deleted := [`QIso.Supplement.Alternating.quotient_cover,
    `QIso.Supplement.Alternating.augmentation, `QIso.Supplement.Alternating.small_dimension,
    `QIso.Supplement.Alternating.permutation_pair, `QIso.Supplement.Alternating.Cover.block,
    `QIso.Supplement.Alternating.Block.no_pair, `QIso.Supplement.Alternating.Block.transport,
    `QIso.Supplement.Alternating.bound, `QIso.Supplement.Alternating.pair_bound,
    `QIso.Supplement.Alternating.delta_free, `QIso.Supplement.Alternating.prescribe,
    `QIso.Supplement.Alternating.independent, `QIso.Supplement.Alternating.Block.full,
    `QIso.Supplement.Alternating.Block.Apart.local_injective,
    `QIso.Supplement.Alternating.Block.Apart.transfers,
    `QIso.Supplement.Alternating.Block.Apart.injective, `QIso.Supplement.Alternating.Block.Apart.edge,
    `QIso.Supplement.Alternating.Edge.differences,
    `QIso.Supplement.Alternating.Differences.section_of_differences]
  let legacy := [`QIso.Supplement.SmallBaseInput, `QIso.Supplement.SmallBaseInput.restrict,
    `QIso.Supplement.NonalternatingInput, `QIso.Supplement.NonalternatingInput.restrict]
  let other := [`QIso.Supplement.AutOrderInput, `QIso.Supplement.SimpleOrderInput,
    `QIso.Supplement.RepresentationInput, `QIso.Supplement.LinearOrderInput,
    `QIso.Supplement.PairInput, `QIso.Supplement.SchreierInput,
    `QIso.Factors.PairGeneration, `QIso.Factors.Schreier]
  let external := other ++ [`QIso.Supplement.ComponentInput, `QIso.Factors.PrimitiveSize,
    `QIso.Supplement.OrderInput]
  let primitive := [`QIso.Supplement.ComponentInput, `QIso.Supplement.Primitive.regular,
    `QIso.Supplement.Primitive.faithful_conjugation, `QIso.Supplement.Primitive.simple_factor,
    `QIso.Supplement.Primitive.Rows.surjective, `QIso.Supplement.Primitive.Rows.order,
    `QIso.Supplement.Primitive.Rows.detects, `QIso.Supplement.Primitive.Rows.component,
    `QIso.Supplement.Primitive.Rows.same_degree, `QIso.Supplement.Primitive.Rows.diagonal,
    `QIso.Supplement.Primitive.Rows.point_injective, `QIso.Supplement.Primitive.economical,
    `QIso.Supplement.Primitive.Rows.alternate_product, `QIso.Supplement.Primitive.Rows.six_cost,
    `QIso.Supplement.Primitive.pay_component]
  let reverse := [`QIso.Supplement.Primitive.Section.product_small,
    `QIso.Supplement.Primitive.Section.product_large, `QIso.Supplement.Primitive.Square.order,
    `QIso.Supplement.Primitive.Square.left_meets, `QIso.Supplement.Primitive.Square.faithful,
    `QIso.Supplement.Primitive.Square.self_normalizing,
    `QIso.Supplement.Primitive.Square.maximal_stabilizer]
  inspect `QIso.Supplement.ComponentInput.full true primitive
    (legacy ++ other ++ [`QIso.Supplement.ComponentInput.of_full])
  inspect `QIso.Supplement.ComponentInput.of_full true reverse
    (legacy ++ other ++ [`QIso.Supplement.ComponentInput.full])
  inspect `QIso.Supplement.Alternating.large_deleted true deleted (legacy ++ external ++ [
    `QIso.Supplement.ExtendedNatural, `QIso.Supplement.Deletion.Section.model])
  inspect `QIso.Supplement.SmallBaseInput.restrict true
    [`QIso.Supplement.base_bound, `QIso.Supplement.PermutationConstituent.alternating] []
  inspect `QIso.Supplement.NonalternatingInput.restrict true
    [`QIso.Supplement.NonalternatingInput, `QIso.Supplement.Dense.absolute]
    [`QIso.Supplement.SmallBaseInput]
  let linearCase := [`QIso.Supplement.LinearModel.lift_source,
    `QIso.Supplement.LinearModel.lift_sl, `QIso.Steinberg.Cover.sl_closed,
    `QIso.Supplement.Commuting.charge, `QIso.Supplement.Commuting.regular,
    `QIso.Supplement.Commuting.shifted, `QIso.Supplement.Commuting.pairs,
    `QIso.Supplement.LinearModel.rectangle, `QIso.Supplement.LinearModel.defining,
    `QIso.Supplement.LinearModel.torus, `QIso.Supplement.LinearModel.detect,
    `QIso.Supplement.LinearModel.read_inj, `QIso.Supplement.LinearModel.split_bound,
    `QIso.Supplement.Commuting.cubic, `QIso.Supplement.LinearModel.binary_bound,
    `QIso.Supplement.LinearModel.propagate, `QIso.Supplement.LinearModel.vanish,
    `QIso.Supplement.LinearModel.ParallelZero.bracket,
    `QIso.Supplement.LinearModel.back_root, `QIso.Supplement.LinearModel.orient,
    `QIso.Supplement.LinearModel.Column.change, `QIso.Supplement.LinearModel.Column.intertwine,
    `QIso.Supplement.LinearModel.injection, `QIso.Supplement.LinearModel.natural,
    `QIso.Supplement.LinearModel.scalars, `QIso.Supplement.LinearModel.image]
  inspect `QIso.Supplement.LinearModel.large_linear true linearCase (legacy ++ external ++ [
    `QIso.Supplement.ExtendedNatural, `QIso.Supplement.PermutationConstituent,
    `QIso.Supplement.RowIdentification, `QIso.Supplement.MatrixAutomorphismInput])
  let polarCase := [`QIso.Supplement.PolarModel.center_size,
    `QIso.Supplement.PolarModel.center_power, `QIso.Supplement.PolarModel.Cover.lift,
    `QIso.Supplement.PolarModel.Cover.unique, `QIso.Supplement.PolarModel.levi_lift,
    `QIso.Supplement.PolarModel.Matches.visible, `QIso.Supplement.Index.form_order,
    `QIso.Supplement.PolarModel.order, `QIso.Supplement.LinearModel.levi_vanish,
    `QIso.Supplement.LinearModel.rectangle, `QIso.Supplement.LinearModel.defining_of_order,
    `QIso.Supplement.LinearModel.split_data, `QIso.Supplement.LinearModel.single_inj,
    `QIso.Supplement.Commuting.labels, `QIso.Supplement.Toric.Cubes.independent,
    `QIso.Supplement.Toric.Cubes.common, `QIso.Supplement.LinearModel.Levi.cubic,
    `QIso.Supplement.LinearModel.Levi.large_field, `QIso.Supplement.LinearModel.Levi.small_field,
    `QIso.Supplement.Recognition.derived_root, `QIso.Supplement.Recognition.step_quad,
    `QIso.Supplement.PolarModel.Roots.bracket, `QIso.Supplement.PolarModel.Matches.root,
    `QIso.Supplement.PolarModel.propagate, `QIso.Supplement.PolarModel.restriction,
    `QIso.Supplement.PolarModel.Parallel.contract, `QIso.Supplement.PolarModel.Parallel.change,
    `QIso.Supplement.PolarModel.Parallel.action, `QIso.Supplement.PolarModel.Parallel.backward,
    `QIso.Supplement.PolarModel.Parallel.decomposition, `QIso.Supplement.PolarModel.Column.extend,
    `QIso.Supplement.PolarModel.Intertwines.inj, `QIso.Supplement.PolarModel.match_group,
    `QIso.Supplement.PolarModel.natural, `QIso.Supplement.Isometry.perfect,
    `QIso.Supplement.PolarModel.rank_one, `QIso.Supplement.PolarModel.scalar_field]
  inspect `QIso.Supplement.PolarModel.large_polar true polarCase (legacy ++ external ++ [
    `QIso.Supplement.ExtendedNatural, `QIso.Supplement.PermutationConstituent,
    `QIso.Supplement.LinearModel.large_linear, `QIso.Supplement.RowIdentification,
    `QIso.Supplement.MatrixAutomorphismInput])
  let classicalCase := polarCase ++ linearCase ++ [
    `QIso.Supplement.PolarModel.large_polar, `QIso.Supplement.PolarModel.extended,
    `QIso.Supplement.PolarModel.comparison, `QIso.Supplement.PolarModel.chart,
    `QIso.Supplement.Classical.presentation, `QIso.Supplement.LinearImage.model]
  inspect `QIso.Supplement.LargeClassical.representation true classicalCase (legacy ++ external ++ [
    `QIso.Supplement.PermutationConstituent, `QIso.Supplement.RowIdentification,
    `QIso.Supplement.MatrixAutomorphismInput])
  let classification := deleted ++ classicalCase ++ [`QIso.Supplement.LargeClassical.representation,
    `QIso.Supplement.Alternating.large_deleted,
    `QIso.Supplement.large_alternatives, `QIso.Supplement.RepresentationInput,
    `QIso.Supplement.LinearModel.large_linear, `QIso.Supplement.LinearModel.extended,
    `QIso.Supplement.Deletion.Section.model,
    `QIso.Supplement.ExtendedNatural.descend]
  inspect `QIso.Supplement.constituent true (classification ++
    [`QIso.Supplement.large_copy, `QIso.Supplement.high_degree, `QIso.Supplement.Deletion.alt_copy]) legacy
  inspect `QIso.Supplement.Implementer.classified true classification legacy
  let normalizer := classification ++ [`QIso.Supplement.Matrix.Frame.force_section,
    `QIso.Supplement.Matrix.Frame.Projection.large_simple,
    `QIso.Supplement.LargeSection.cheap, `QIso.Supplement.Implementer.restriction,
    `QIso.Supplement.Implementer.separate, `QIso.Supplement.Implementer.before_classification,
    `QIso.Supplement.Implementer.classified, `QIso.Supplement.Deletion.Model.cyclic,
    `QIso.Supplement.Implementer.transported_scalar, `QIso.Supplement.Implementer.same_values,
    `QIso.Supplement.Isometry.universal_support, `QIso.Supplement.Isometry.derived_count,
    `QIso.Supplement.Isometry.support_bound, `QIso.Factors.PairGeneration]
  let retired := legacy ++ [`QIso.Supplement.OuterIndexInput, `QIso.Supplement.OuterIndexInput.order,
    `QIso.Supplement.Matrix.Frame.Projection.simple_cost]
  inspect `QIso.Supplement.small_index true normalizer (retired ++ [
    `QIso.Supplement.RowIdentification, `QIso.Supplement.MatrixAutomorphismInput,
    `QIso.Supplement.ComponentInput, `QIso.Supplement.OrderInput,
    `QIso.Factors.PrimitiveSize, `QIso.Factors.Schreier])
  let recognition := [`QIso.Supplement.Recognition.identify,
    `QIso.Supplement.Recognition.common_quotient, `QIso.Supplement.Recognition.Local.lift,
    `QIso.Supplement.Recognition.ordinary_minimal, `QIso.Supplement.Recognition.graph_large,
    `QIso.Supplement.Recognition.dual_preserves, `QIso.Supplement.Recognition.exact_part,
    `QIso.Supplement.Recognition.polar_minimal, `QIso.Supplement.Recognition.symmetry_bound,
    `QIso.Supplement.Recognition.derived_root, `QIso.Supplement.Recognition.flag_p,
    `QIso.Supplement.Recognition.after_one, `QIso.Supplement.Recognition.move_extension,
    `QIso.Supplement.Recognition.index_step, `QIso.Supplement.Recognition.cancel_line,
    `QIso.Supplement.Recognition.ordinary_ne_polar,
    `QIso.Supplement.Recognition.orth_forward, `QIso.Supplement.Recognition.between_iff,
    `QIso.Supplement.Recognition.Collineation.field, `QIso.Supplement.Recognition.unit_count,
    `QIso.Supplement.Recognition.Collineation.dim, `QIso.Supplement.Recognition.Collineation.half,
    `QIso.Supplement.Recognition.marked_half, `QIso.Supplement.Recognition.unitary_width,
    `QIso.Supplement.Recognition.alternating_width, `QIso.Supplement.Recognition.Collineation.family_eq]
  inspect `QIso.Supplement.recognize_rows true recognition (retired ++ external ++
    [`QIso.Supplement.MatrixAutomorphismInput])
  inspect `QIso.Supplement.Recognition.identify true [`QIso.Supplement.Recognition.common_quotient]
    (external ++ [`QIso.Supplement.SimpleImage, `QIso.Supplement.RowIdentification])
  let realization := [`QIso.Supplement.Realization.linear_case,
    `QIso.Supplement.Realization.ordinary_joins, `QIso.Supplement.Realization.polar_case,
    `QIso.Supplement.Realization.transpose_generator, `QIso.Supplement.Realization.dual_generated,
    `QIso.Supplement.Realization.Lift.triangle, `QIso.Supplement.Realization.compare_choices,
    `QIso.Supplement.Realization.compatible_sum, `QIso.Supplement.Realization.Lifted.on_line,
    `QIso.Supplement.Realization.Lifted.field, `QIso.Supplement.Realization.level_connected,
    `QIso.Supplement.Realization.pairing_rule, `QIso.Supplement.Realization.extend_lift,
    `QIso.Supplement.Realization.Implements.induces]
  inspect `QIso.Supplement.Realization.generators true realization
    (external ++ [`QIso.Supplement.MatrixAutomorphismInput, `QIso.Supplement.SimpleImage])
  let projective := recognition ++ realization ++ [`QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms, `QIso.Supplement.Realization.generators,
    `QIso.Supplement.projective_of_rows, `QIso.Supplement.automorphisms_of_generators]
  inspect `QIso.Supplement.projective_law true projective (retired ++ external)
  let pairs := [`QIso.Supplement.AltAction.shift, `QIso.Supplement.AltAction.follow,
    `QIso.Supplement.AltAction.generate, `QIso.Supplement.AltAction.two_swaps]
  let linearPairs := [`QIso.Supplement.SL.signed, `QIso.Supplement.SL.exchange,
    `QIso.Supplement.SL.Signed.move, `QIso.Supplement.SL.Signed.diagonal,
    `QIso.Supplement.SL.finish, `QIso.Supplement.SL.difference,
    `QIso.Supplement.SL.signs_generate, `QIso.Supplement.SL.fill, `QIso.Supplement.SL.isolate,
    `QIso.Supplement.SL.rotate, `QIso.Supplement.LinearPair.close]
  inspect `QIso.Supplement.SL.pair true linearPairs (retired ++ external)
  inspect `QIso.Supplement.LinearImage.model true [`QIso.Supplement.special_range,
    `QIso.Supplement.special_derived] (retired ++ external)
  let polarPairs := [`QIso.Supplement.PolarPair.pair_chart, `QIso.Supplement.PolarPair.maximal_chart,
    `QIso.Supplement.FullDegree.scalar_formula, `QIso.Supplement.PolarPair.residual_slide,
    `QIso.Supplement.PolarPair.Packet.hit_E, `QIso.Supplement.PolarPair.Packet.hit_F,
    `QIso.Supplement.PolarPair.packet, `QIso.Supplement.PolarPair.three_norms,
    `QIso.Supplement.PolarPair.Packet.separate, `QIso.Supplement.PolarPair.Lowers.exponent,
    `QIso.Supplement.PolarPair.Packet.lowers, `QIso.Supplement.PolarPair.Packet.regular,
    `QIso.Supplement.Rotation.coefficients, `QIso.Supplement.Rotation.recover,
    `QIso.Supplement.Rotation.braid, `QIso.Supplement.Rotation.rotations,
    `QIso.Supplement.Rotation.cycle, `QIso.Supplement.Rotation.twice,
    `QIso.Supplement.Rotation.inner, `QIso.Supplement.Rotation.isolate,
    `QIso.Supplement.PolarPair.Packet.residual_sign, `QIso.Supplement.PolarPair.Packet.elementary,
    `QIso.Supplement.PolarPair.tail_coefficient, `QIso.Supplement.PolarPair.Roots.probe,
    `QIso.Supplement.Rotation.finite_sign, `QIso.Supplement.SL.weights,
    `QIso.Supplement.PolarPair.Packet.positive,
    `QIso.Supplement.PolarPair.Packet.negative, `QIso.Supplement.PolarPair.Packet.gets_central,
    `QIso.Supplement.PolarPair.read_extra, `QIso.Supplement.PolarPair.Packet.points,
    `QIso.Supplement.PolarPair.FullAt.escape, `QIso.Supplement.PolarPair.everywhere,
    `QIso.Supplement.PolarPair.Packet.criterion, `QIso.Supplement.PolarPair.simple_quotient]
  inspect `QIso.Supplement.PolarPair.pair true polarPairs (retired ++ external)
  let classicalPairs := polarPairs ++ [`QIso.Supplement.PolarPair.pair, `QIso.Supplement.LinearImage.model,
    `QIso.Supplement.Classical.presentation, `QIso.Supplement.SL.pair]
  inspect `QIso.Supplement.ClassicalFrom.pair true classicalPairs (retired ++ external)
  inspect `QIso.Supplement.LargeClassical.pair true classicalPairs (retired ++ external)
  let altOut := [`QIso.Supplement.AltAction.series, `QIso.Supplement.AltAction.series_short,
    `QIso.Supplement.AltAction.squares, `QIso.Supplement.AltAction.alternatives,
    `QIso.Supplement.AltAction.compare_two, `QIso.Supplement.AltAction.compare_large,
    `QIso.Supplement.AltAction.repeated, `QIso.Supplement.AltAction.Family.common,
    `QIso.Supplement.AltAction.Family.letters, `QIso.Supplement.AltAction.Via.commutator]
  let classicalOut := [`QIso.Supplement.Isometry.step_small, `QIso.Supplement.commutator_along_steps,
    `QIso.Supplement.Isometry.relocate_steps, `QIso.Supplement.Recognition.index_step,
    `QIso.Supplement.Outer.classical_series, `QIso.Supplement.Realization.generators,
    `QIso.Supplement.Outer.direct_series, `QIso.Supplement.Outer.field_comm,
    `QIso.Supplement.Outer.fixed_pairing, `QIso.Supplement.Outer.Implements.multiplier,
    `QIso.Supplement.Outer.fixed_refinement, `QIso.Supplement.Outer.invariant_zero,
    `QIso.Supplement.Outer.By.inner, `QIso.Supplement.Outer.derived_outer]
  inspect `QIso.Supplement.AltAction.pair true pairs (retired ++ external)
  inspect `QIso.Supplement.AltAction.solvable true altOut (retired ++ external)
  inspect `QIso.Supplement.Outer.classical_solvable true classicalOut (retired ++ external)
  let powers := [`QIso.Supplement.Orders.scalar_powers, `QIso.Supplement.Orders.proportional,
    `QIso.Supplement.Orders.center_units, `QIso.Supplement.Orders.multiples, `QIso.Supplement.Orders.projective_element,
    `QIso.Supplement.Orders.small]
  let smallSL := [`QIso.Supplement.OrderTest.linear, `QIso.Supplement.OrderTest.long,
    `QIso.Supplement.SL.long_element, `QIso.Supplement.SL.detected, `QIso.Supplement.SL.image_order]
  inspect `QIso.Supplement.OrderTest.bound true powers (retired ++ external)
  inspect `QIso.Supplement.SLImage.split true smallSL (retired ++ external)
  let tests := powers ++ smallSL ++ [`QIso.Supplement.OrderTest.bound, `QIso.Supplement.SLImage.split]
  inspect `QIso.Supplement.ExtendedNatural.classical_quotient true
    [`QIso.Supplement.compare_images, `QIso.Supplement.extension_irreducible,
      `QIso.Supplement.centralQuotient] (retired ++ external)
  inspect `QIso.Supplement.RepresentationInput.bound true
    [`QIso.Supplement.ExtendedNatural.classical_quotient, `QIso.Supplement.LinearOrderInput]
    (retired ++ [`QIso.Supplement.LinearOrderInput.full])
  inspect `QIso.Supplement.LinearOrderInput.full true
    (tests ++ [`QIso.Supplement.LinearOrderInput, `QIso.Supplement.RepresentationInput])
    (retired ++ [`QIso.Supplement.RepresentationInput.bound])
  let quotient := [`QIso.Supplement.SL.projective, `QIso.Supplement.SL.projective_size,
    `QIso.Supplement.SL.degree, `QIso.Supplement.SL.det_model, `QIso.Supplement.SL.coordinates,
    `QIso.Supplement.SL.kernel, `QIso.Supplement.SL.central, `QIso.Supplement.SL.align,
    `QIso.Supplement.SL.orbit, `QIso.Supplement.SL.Along.commutes,
    `QIso.Supplement.Recognition.projective_step, `QIso.Supplement.central_kernel,
    `QIso.Supplement.SL.derived, `QIso.Supplement.special_derived_of]
  inspect `QIso.Supplement.SLImage.projective true quotient (retired ++ external)
  let projectiveLine := [`QIso.Supplement.ProjectiveLine.match_points,
    `QIso.Supplement.ProjectiveLine.translations, `QIso.Supplement.ProjectiveLine.Chart.normalized,
    `QIso.Supplement.ProjectiveLine.Chart.interchange, `QIso.Supplement.ProjectiveLine.Chart.affine,
    `QIso.Supplement.ProjectiveLine.translation_law, `QIso.Supplement.ProjectiveLine.square_law,
    `QIso.Supplement.ProjectiveLine.field, `QIso.Supplement.SL.difference,
    `QIso.Supplement.ProjectiveLine.Chart.covers, `QIso.Supplement.faithful_lines]
  inspect `QIso.Supplement.ProjectiveLine.direct true projectiveLine (retired ++ external)
  let linQuot := quotient ++ [`QIso.Supplement.special_derived,
    `QIso.Supplement.Outer.ordinary_realizations, `QIso.Supplement.Realization.linear_case,
    `QIso.Supplement.Recognition.ordinary_minimal, `QIso.Supplement.Realization.dual_generated,
    `QIso.Supplement.Recognition.ordinary_lt, `QIso.Supplement.Realization.simultaneous_outside,
    `QIso.Supplement.Realization.Compatible.sum, `QIso.Supplement.Realization.triangle_sum]
  let linOut := linQuot ++ projectiveLine ++ [`QIso.Supplement.Outer.ordinary_series,
    `QIso.Supplement.Outer.linear_series, `QIso.Supplement.SLImage.projective,
    `QIso.Supplement.ProjectiveLine.direct, `QIso.Supplement.Outer.line_series,
    `QIso.Supplement.Outer.transport]
  inspect `QIso.Supplement.SLImage.solvable true linOut (retired ++ external)
  let ordinary := [`QIso.Supplement.Index.Linear.projective_degree,
    `QIso.Supplement.Index.Linear.support_bound, `QIso.Supplement.Index.Linear.degree,
    `QIso.Supplement.Index.Linear.incidence, `QIso.Supplement.Index.Linear.move_blocks,
    `QIso.Supplement.Index.Linear.free, `QIso.Supplement.Index.Linear.single,
    `QIso.Supplement.Index.Linear.double, `QIso.Supplement.Index.Linear.common_axis,
    `QIso.Supplement.Index.Linear.offsets, `QIso.Supplement.Index.Linear.axis_offset,
    `QIso.Supplement.Index.Linear.impossible, `QIso.Supplement.Index.binary_margin,
    `QIso.Supplement.Index.projective_matrices, `QIso.Supplement.Index.field_units,
    `QIso.Supplement.Index.linear_order, `QIso.Supplement.Index.ordinary_bound]
  inspect `QIso.Supplement.LinearImage.order true (linQuot ++ ordinary) (retired ++ external)
  let shortCosts := [`QIso.Supplement.Index.low_bits, `QIso.Supplement.Index.small_cost,
    `QIso.Supplement.Index.at_most_six, `QIso.Supplement.Index.line_log,
    `QIso.Supplement.Index.short_log, `QIso.Supplement.Index.Linear.projective_lower,
    `QIso.Supplement.Index.line_lower, `QIso.Supplement.Index.Linear.two_copies,
    `QIso.Supplement.Index.affine_relations, `QIso.Supplement.LinearImage.order,
    `QIso.Supplement.LinearImage.projective, `QIso.Supplement.ProjectiveLine.direct]
  inspect `QIso.Supplement.SLImage.order true
    (linQuot ++ ordinary ++ shortCosts ++ projectiveLine) (retired ++ external)
  let sizes := ordinary ++ [`QIso.Supplement.Index.support_bound, `QIso.Supplement.Index.character_count,
    `QIso.Supplement.Index.find, `QIso.Supplement.Index.two_of_set, `QIso.Supplement.Index.transport,
    `QIso.Supplement.FullDegree.gain, `QIso.Supplement.FullDegree.split,
    `QIso.Supplement.FullDegree.nonflat, `QIso.Supplement.FullDegree.visible,
    `QIso.Supplement.FullDegree.orbit, `QIso.Supplement.FullDegree.lower,
    `QIso.Supplement.FullDegree.cover, `QIso.Supplement.FullDegree.coefficient,
    `QIso.Supplement.FullDegree.central_commutator, `QIso.Supplement.FullDegree.dual,
    `QIso.Supplement.FullDegree.reach, `QIso.Supplement.FullDegree.class_two,
    `QIso.Supplement.FullDegree.exists_param, `QIso.Supplement.Index.Isometric.count_chart,
    `QIso.Supplement.FullDegree.binary_shell, `QIso.Supplement.Recognition.mimic_steps,
    `QIso.Supplement.PolarIndex.pair,
    `QIso.Supplement.Index.Columns.return_pivot, `QIso.Supplement.Index.Cross.lift_row, `QIso.Supplement.Index.Isometric.Axes.paired,
    `QIso.Supplement.Index.Isometric.Axes.central, `QIso.Supplement.Index.double_bound,
    `QIso.Supplement.Index.form_order, `QIso.Supplement.Index.triangular,
    `QIso.Supplement.Index.similitudes, `QIso.Supplement.Index.graph_cost,
    `QIso.Supplement.Index.field_units, `QIso.Supplement.Index.polar_units,
    `QIso.Supplement.Index.ten_log, `QIso.Supplement.Index.ten_order,
    `QIso.Supplement.Index.last_plane, `QIso.Supplement.Index.triangular_until,
    `QIso.Supplement.Index.model_bound, `QIso.Supplement.Outer.realizations,
    `QIso.Supplement.Outer.Implements.multiplier]
  inspect `QIso.Supplement.ClassicalFrom.order true sizes (retired ++ external)
  inspect `QIso.Supplement.OrderInput.full true (sizes ++ shortCosts ++ projectiveLine ++ primitive ++ [
    `QIso.Supplement.OrderInput, `QIso.Supplement.OrderInput.components,
    `QIso.Supplement.SLImage.order, `QIso.Supplement.ClassicalFrom.order]) (retired ++ other ++ [
    `QIso.Supplement.ComponentInput.of_full, `QIso.Supplement.OrderInput.of_full])
  inspect `QIso.Supplement.OrderInput.of_full true reverse
    (retired ++ other ++ [`QIso.Supplement.OrderInput.full])
  let intrinsic := [`QIso.Supplement.Threshold.Test.bound, `QIso.Supplement.Threshold.height_bound,
    `QIso.Supplement.Threshold.action, `QIso.Supplement.Threshold.degree, `QIso.Overlap.leastIndex_action,
    `QIso.Supplement.Orders.scalar_powers, `QIso.Supplement.Orders.proportional,
    `QIso.Supplement.Orders.multiples, `QIso.Supplement.Threshold.binary]
  inspect `QIso.Supplement.Threshold.Test.bound true intrinsic.tail (retired ++ external)
  inspect `QIso.Supplement.Inputs.of_linear_order true [
    `QIso.Supplement.LinearOrderInput.aut, `QIso.Supplement.Threshold.Square.test,
    `QIso.Supplement.Threshold.square_of_order, `QIso.Supplement.Index.aut_two]
    (retired ++ [`QIso.Supplement.RepresentationInput, `QIso.Supplement.LinearOrderInput.full])
  inspect `QIso.Supplement.Inputs.of_simple_order true [
    `QIso.Supplement.SimpleOrderInput, `QIso.Supplement.SimpleOrderInput.bound]
    (retired ++ [`QIso.Supplement.RepresentationInput, `QIso.Supplement.LinearOrderInput])
  let binaryForm := [`QIso.Supplement.BinaryForm.change_of_form,
    `QIso.Supplement.BinaryForm.preserves, `QIso.Supplement.BinaryForm.commute_change,
    `QIso.Supplement.BinaryForm.abelian, `QIso.Supplement.BinaryForm.normalize,
    `QIso.Supplement.BinaryForm.orthogonal]
  let lowPolar := binaryForm ++ [`QIso.Supplement.LowPolar.low, `QIso.Supplement.LowPolar.minimum,
    `QIso.Supplement.LowPolar.linear_image, `QIso.Supplement.LowPolar.split_two,
    `QIso.Supplement.LowPolar.three_four, `QIso.Supplement.LowPolar.five_six,
    `QIso.Supplement.LowPolar.derived, `QIso.Supplement.LowPolar.field_square,
    `QIso.Supplement.LowPolar.torus, `QIso.Supplement.LowPolar.distinct,
    `QIso.Supplement.LowPolar.two_savings, `QIso.Supplement.LowPolar.level,
    `QIso.Supplement.LowPolar.directions, `QIso.Supplement.LowPolar.index,
    `QIso.Supplement.LowPolar.long, `QIso.Supplement.LowPolar.full_chart,
    `QIso.Supplement.LowPolar.twisted_null]
  let polarOrders := lowPolar ++ [`QIso.Supplement.PolarIndex.medium, `QIso.Supplement.PolarIndex.direct,
    `QIso.Supplement.PolarIndex.order, `QIso.Supplement.PolarIndex.margin,
    `QIso.Supplement.PolarIndex.aut_margin, `QIso.Supplement.Index.polar_order,
    `QIso.Supplement.Index.least, `QIso.Supplement.PolarIndex.minimum,
    `QIso.Supplement.Index.Isometric.lower, `QIso.Supplement.PolarIndex.null,
    `QIso.Supplement.PolarIndex.chart, `QIso.Supplement.Index.Isometric.count,
    `QIso.Supplement.Threshold.Square.test]
  inspect `QIso.Supplement.ClassicalFrom.reduce true polarOrders
    (retired ++ [`QIso.Supplement.AutOrderInput, `QIso.Supplement.LinearOrderInput,
      `QIso.Supplement.SimpleOrderInput, `QIso.Supplement.RepresentationInput,
      `QIso.Supplement.OrderInput, `QIso.Supplement.PairInput, `QIso.Supplement.SchreierInput])
  let current := polarOrders ++ [`QIso.Supplement.ClassicalFrom.reduce] ++ intrinsic ++ tests ++ deleted ++ classicalCase ++ [
    `QIso.Supplement.AutOrderInput, `QIso.Supplement.Threshold.choice,
    `QIso.Supplement.Threshold.bounds, `QIso.Supplement.Threshold.repeated,
    `QIso.Supplement.Threshold.bound, `QIso.Supplement.Threshold.scalars,
    `QIso.Supplement.Threshold.ambient, `QIso.Supplement.Threshold.faithful,
    `QIso.Supplement.Threshold.large, `QIso.Separation.Extension.unique,
    `QIso.Supplement.Implementer.summand, `QIso.Clifford.Motion.copies,
    `QIso.Supplement.Matrix.Frame.force_section, `QIso.Supplement.Matrix.Frame.Projection.large_simple,
    `QIso.Supplement.Implementer.separate, `QIso.Supplement.Implementer.classified_of,
    `QIso.Supplement.Implementer.expense, `QIso.Supplement.Deletion.Model.cyclic,
    `QIso.Supplement.Implementer.transported_scalar, `QIso.Supplement.Implementer.same_values,
    `QIso.Supplement.Isometry.universal_support, `QIso.Supplement.Isometry.derived_count,
    `QIso.Supplement.Isometry.support_bound, `QIso.Factors.PairGeneration,
    `QIso.Supplement.constituent_of, `QIso.Supplement.Deletion.alt_copy,
    `QIso.Supplement.LargeClassical.representation, `QIso.Supplement.Alternating.large_deleted,
    `QIso.Supplement.alternatives_of, `QIso.Supplement.ExtendedNatural.descend,
    `QIso.Supplement.LinearModel.large_linear, `QIso.Supplement.LinearModel.extended,
    `QIso.Supplement.Deletion.Section.model]
  let previous := [`QIso.Supplement.LinearOrderInput, `QIso.Supplement.LinearOrderInput.full,
    `QIso.Supplement.RepresentationInput,
    `QIso.Supplement.SimpleOrderInput, `QIso.Supplement.small_index,
    `QIso.Supplement.primitive_of_classification, `QIso.Supplement.primitive_of_index,
    `QIso.Supplement.Implementer.classified, `QIso.Supplement.constituent]
  inspect `QIso.Supplement.primitive_of_automorphisms true current
    (retired ++ previous ++ [`QIso.Supplement.ComponentInput, `QIso.Supplement.OrderInput,
      `QIso.Factors.PrimitiveSize, `QIso.Factors.Schreier])
  let reduced := current ++ linOut ++ shortCosts ++ sizes ++ primitive ++ pairs ++ linearPairs ++ classicalPairs ++ altOut ++ classicalOut ++ [
    `QIso.Supplement.OrderInput.full, `QIso.Supplement.ClassicalFrom.order,
    `QIso.Supplement.SLImage.order, `QIso.Supplement.SLImage.solvable,
    `QIso.Supplement.ComponentInput.full,
    `QIso.Supplement.LinearImage.pair, `QIso.Supplement.SLImage.pair, `QIso.Supplement.SL.pair, `QIso.Supplement.pair_image,
    `QIso.Supplement.ClassicalFrom.pair, `QIso.Supplement.PairInput.full,
    `QIso.Supplement.SchreierInput.full, `QIso.Supplement.ClassicalFrom.solvable, `QIso.Supplement.Outer.transport,
    `QIso.Supplement.pair_transport, `QIso.Supplement.AltAction.pair,
    `QIso.Supplement.AltAction.solvable, `QIso.Supplement.Outer.classical_solvable]
  let oldInputs := previous ++ [`QIso.Supplement.Inputs.of_linear_order,
    `QIso.Supplement.Inputs.of_simple_order, `QIso.Supplement.Inputs.of_representation,
    `QIso.Supplement.RepresentationInput.bound, `QIso.Supplement.Inputs.of_full, `QIso.Supplement.ComponentInput.of_full,
    `QIso.Supplement.OrderInput.of_full, `QIso.Supplement.ComponentInput.restrict,
    `QIso.Supplement.PairInput.of_full,
    `QIso.Supplement.SchreierInput.of_full]
  inspect `QIso.Supplement.Inputs.laws true reduced (retired ++ oldInputs)
  let route := [`QIso.SourcePlan.plan, `QIso.Rebuilt.program, `QIso.FibreWindow.run]
  let colors := [`QIso.Supplement.Colors.rank, `QIso.Supplement.Colors.filterLeaf,
    `QIso.Supplement.Colors.access, `QIso.WideBoard.prepared]
  let outputs := [`QIso.Supplement.Colors.answer, `QIso.Supplement.Colors.total,
    `QIso.Sims.Cache.finish, `QIso.Records.join]
  let reader := [`QIso.Supplement.Trace.replay, `QIso.Supplement.Trace.terminal,
    `QIso.Supplement.Trace.token, `QIso.Supplement.Trace.sequence]
  let forbidden := [`QIso.Supplement.Trace.code, `QIso.Supplement.Trace.recordOf,
    `QIso.Supplement.Trace.latinCode, `QIso.Rebuilt.answer, `QIso.Supplement.Colors.answer,
    `QIso.Supplement.Colors.Tagged.answer]
  inspect `QIso.Supplement.Inputs.certified true (route ++ [
    `QIso.Supplement.Inputs.colored, `QIso.Supplement.Inputs.representations,
    `QIso.Supplement.primitive_of_automorphisms, `QIso.Supplement.Threshold.choice,
    `QIso.Supplement.projective_law, `QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms,
    `QIso.Supplement.Colors.ordinary_correct, `QIso.Supplement.Colors.latin_correct,
    `QIso.Supplement.Trace.replay_reads, `QIso.Supplement.Trace.all_close,
    `QIso.Supplement.Trace.length_formula, `QIso.Supplement.Trace.menu_iff]) []
  inspect `QIso.Supplement.Inputs.allOrders true (route ++ [
    `QIso.Supplement.Inputs.representations, `QIso.Supplement.AllOrders.Cut.correct,
    `QIso.Supplement.AllOrders.Direct.correct, `QIso.Supplement.AllOrders.Direct.rejection,
    `QIso.Supplement.AllOrders.Direct.sift_bound, `QIso.Supplement.Trace.all_close,
    `QIso.Supplement.Trace.length_formula, `QIso.Supplement.Trace.menu_iff,
    `QIso.Supplement.Cayley.transported, `QIso.Supplement.Cayley.uncolored,
    `QIso.Supplement.Colors.Tagged.aggregate_bound, `QIso.Supplement.Colors.total_bound]) []
  inspect `QIso.Supplement.Colors.ordinary false (route ++ colors ++ outputs) []
  inspect `QIso.Supplement.Colors.latin false (route ++ colors ++ outputs ++ [
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Supplement.Colors.Tagged.aggregate]) []
  inspect `QIso.Supplement.Trace.plain false (route ++ reader) forbidden
  inspect `QIso.Supplement.Trace.plainLatin false (route ++ reader) forbidden
  inspect `QIso.Supplement.Trace.ordinaryReader false (route ++ reader ++ colors) forbidden
  inspect `QIso.Supplement.Trace.taggedReader false (route ++ reader ++ colors) forbidden
  inspect `QIso.Supplement.Inputs.withVerificationCounts true [
    `QIso.Supplement.Inputs.allOrders, `QIso.Supplement.Verification.orderCut_eq,
    `QIso.Supplement.Verification.tracks_walk, `QIso.Supplement.Verification.tracks_scan,
    `QIso.Supplement.Verification.direct_count, `QIso.Supplement.Verification.ledger,
    `QIso.Supplement.Verification.plain_weighted, `QIso.Supplement.Verification.color_weighted,
    `QIso.Supplement.Verification.colored_latin_bound] []
  let active := [`QIso.SourcePlan.plan, `QIso.FibreWindow.run, `QIso.Rebuilt.instrument,
    `QIso.Supplement.AllOrders.Direct.attempt, `QIso.Supplement.Verification.Read.select,
    `QIso.Supplement.Verification.walk, `QIso.Supplement.Verification.scan,
    `QIso.Supplement.Verification.price]
  let hidden := forbidden ++ [`QIso.Supplement.AllOrders.Direct.data,
    `QIso.Supplement.AllOrders.Direct.answer, `QIso.Supplement.Verification.charge,
    `QIso.Stack.visits, `QIso.Rebuilt.search, `QIso.Rebuilt.receipts]
  inspect `QIso.Supplement.Verification.Read.table false active hidden
  inspect `QIso.Supplement.Verification.Read.square false active hidden
  inspect `QIso.Supplement.Verification.Read.coloredTable false (active ++ colors) hidden
  inspect `QIso.Supplement.Verification.Read.coloredSquare false (active ++ colors) hidden
  let arrays := [`QIso.Supplement.Grids.run, `QIso.Supplement.Grids.pair,
    `QIso.Supplement.Grids.validate, `QIso.Supplement.Grids.shape, `QIso.Supplement.Grids.line,
    `QIso.Supplement.Grids.mark, `QIso.Input.make, `QIso.Input.entry]
  inspect `QIso.Supplement.Grids.search false arrays [`QIso.Input.decode]
  inspect `QIso.Supplement.Grids.inspect false (arrays ++ [`QIso.Supplement.Verification.finish])
    (hidden ++ [`QIso.Input.decode, `QIso.Supplement.Grids.search])
  inspect `QIso.Supplement.Inputs.grids true (arrays ++ [
    `QIso.Supplement.Inputs.withVerificationCounts, `QIso.Supplement.Grids.mark_spec,
    `QIso.Supplement.Grids.validate_spec, `QIso.Supplement.Grids.agreement,
    `QIso.Supplement.Grids.inspect_bound, `QIso.Supplement.Grids.grids_le]) []
  inspect `QIso.Supplement.Inputs.range true (route ++ [
    `QIso.Supplement.Inputs.representations, `QIso.Supplement.Paper.range_iff,
    `QIso.Supplement.Paper.local_coefficient, `QIso.Supplement.Paper.shift,
    `QIso.Supplement.Paper.coefficient, `QIso.Rebuilt.eventually_checked,
    `QIso.Supplement.Colors.all, `QIso.Supplement.Trace.all]) []
  let compiled := [`QIso.Supplement.Ranking.Comparison.first,
    `QIso.Supplement.Ranking.Comparison.slot, `QIso.Supplement.Ranking.Comparison.build,
    `QIso.Supplement.Ranking.components, `QIso.Supplement.Ranking.fields,
    `QIso.Supplement.Grids.Test.scan, `QIso.Supplement.Colors.pack]
  let omitRanks := [`QIso.Supplement.Colors.rank, `QIso.Supplement.Ranking.join,
    `QIso.Supplement.Ranking.Comparison.classicalTest]
  inspect `QIso.Supplement.Ranking.join false compiled
    [`QIso.Supplement.Colors.rank, `QIso.Supplement.Ranking.Comparison.classicalTest]
  let labels := [`QIso.Supplement.Ranking.lookup, `QIso.Supplement.Ranking.work,
    `QIso.Supplement.Ranking.source, `QIso.Supplement.Ranking.target]
  inspect `QIso.Supplement.Ranking.start false (arrays ++ labels) omitRanks
  inspect `QIso.Supplement.Ranking.read false (arrays ++ labels)
    (hidden ++ omitRanks ++ [`QIso.Supplement.Ranking.start])
  let filtered := [`QIso.Supplement.Colors.filterLeaf, `QIso.Supplement.Colors.access,
    `QIso.WideBoard.prepared]
  inspect `QIso.Supplement.Ranking.solveTable false (route ++ filtered ++ outputs) omitRanks
  inspect `QIso.Supplement.Ranking.solveSquare false (route ++ filtered ++ outputs ++ [
    `QIso.Supplement.Colors.Tagged.answer, `QIso.Supplement.Colors.Tagged.aggregate]) omitRanks
  inspect `QIso.Supplement.Ranking.readTable false (active ++ filtered) (hidden ++ omitRanks)
  inspect `QIso.Supplement.Ranking.readSquare false (active ++ filtered) (hidden ++ omitRanks)
  inspect `QIso.Supplement.Inputs.finiteColors true (reduced ++ projective ++ compiled ++ arrays ++
    labels ++ [
    `QIso.Supplement.primitive_of_automorphisms, `QIso.Supplement.Threshold.choice,
    `QIso.Supplement.projective_law, `QIso.Supplement.recognize_rows,
    `QIso.Supplement.matrix_automorphisms,
    `QIso.Supplement.Inputs.grids, `QIso.Supplement.Paper.bound_eq,
    `QIso.Supplement.Ranking.store, `QIso.Supplement.Ranking.serve,
    `QIso.Supplement.Ranking.join_bound, `QIso.Supplement.Ranking.polynomial,
    `QIso.Supplement.Ranking.Comparison.same_first]) (retired ++ oldInputs)
  IO.println "PATHS PASS polar actions, generation and outer groups from dimension 9 and intrinsic orders in every classical dimension, sharp normalizer threshold, projective scalar counts, all-rank linear orders, generation and outer groups, projective element orders, linear degrees and orders, numerical reduction, classical orders, primitive reduction, alternating, linear and polar representations, linear and polar generation, outer groups, normalizer, recognition, realization, six search results, readers, array checks and stored color ranks"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let fields := getStructureFields env `QIso.Supplement.Inputs
  unless fields == #[`permutation, `pair, `schreier, `nonalternating] do
    throwError "Unexpected Inputs fields {fields}"
  IO.println "INPUTS PASS permutation pair schreier nonalternating"
  let mut items : Std.HashMap Name ConstantInfo := {}
  let mut all : Array Name := #[]
  let mut modules := 0
  let mut frozen := 0
  for i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]!
    unless (`Quasigroup).isPrefixOf n || (`Supplement).isPrefixOf n do continue
    if n == `Quasigroup || n == `Supplement then continue
    modules := modules + 1
    if (`Quasigroup).isPrefixOf n then frozen := frozen + 1
    else IO.println s!"SOURCE {n}"
    for c in env.header.moduleData[i]!.constants do
      if c.isAxiom || getOriginalConstKind? env c.name == some .axiom then
        throwError "Project axiom {c.name}"
      items := items.insert c.name c
      all := all.push c.name
  if frozen != 4754 || modules ≤ frozen then throwError "Incomplete inventory"
  paths items
  let task : CollectAxioms.M Unit := all.forM CollectAxioms.collect
  let (_, audit) := (task.run env).run {}
  let permitted : List Name := [`propext, `Classical.choice, `Quot.sound]
  for ax in audit.axioms do
    unless permitted.contains ax do throwError "Disallowed axiom {ax}"
  IO.println s!"AXIOMS PASS {modules} modules, {all.size} declarations including generated names"
  IO.println s!"Axioms {(audit.axioms.qsort fun a b => a.toString < b.toString).toList}"

#print axioms QIso.Supplement.LargeClassical.order
#print axioms QIso.Supplement.OrderInput.full
#print axioms QIso.Supplement.OrderInput.of_full
#print axioms QIso.Supplement.order_iff_primitive
#print axioms QIso.Supplement.ComponentInput.full
#print axioms QIso.Supplement.ComponentInput.of_full
#print axioms QIso.Supplement.component_iff_primitive
#print axioms QIso.Supplement.SL.pair
#print axioms QIso.Supplement.ClassicalFrom.order
#print axioms QIso.Supplement.ClassicalFrom.solvable
#print axioms QIso.Supplement.ClassicalFrom.reduce
#print axioms QIso.Supplement.primitive_of_automorphisms
#print axioms QIso.Supplement.Threshold.height_bound
#print axioms QIso.Supplement.Inputs.of_linear_order
#print axioms QIso.Supplement.Inputs.of_simple_order
#print axioms QIso.Supplement.OrderTest.bound
#print axioms QIso.Supplement.SLImage.split
#print axioms QIso.Supplement.SL.kernel
#print axioms QIso.Supplement.ProjectiveLine.direct
#print axioms QIso.Supplement.SLImage.order
#print axioms QIso.Supplement.SLImage.solvable
#print axioms QIso.Supplement.PolarPair.pair
#print axioms QIso.Supplement.ClassicalFrom.pair
#print axioms QIso.Supplement.LargeClassical.pair
#print axioms QIso.Supplement.LinearImage.model
#print axioms QIso.Supplement.AltAction.pair
#print axioms QIso.Supplement.AltAction.solvable
#print axioms QIso.Supplement.Outer.classical_series
#print axioms QIso.Supplement.PairInput.full
#print axioms QIso.Supplement.SchreierInput.full
#print axioms QIso.Supplement.Implementer.realized_bound
#print axioms QIso.Supplement.Isometry.derived_bound
#print axioms QIso.Supplement.PolarModel.restriction
#print axioms QIso.Supplement.PolarModel.natural
#print axioms QIso.Supplement.PolarModel.large_polar
#print axioms QIso.Supplement.LargeClassical.representation
#print axioms QIso.Supplement.LinearModel.natural
#print axioms QIso.Supplement.LinearModel.large_linear
#print axioms QIso.Supplement.LinearModel.extended
#print axioms QIso.Supplement.NonalternatingInput.restrict
#print axioms QIso.Supplement.Alternating.large_deleted
#print axioms QIso.Supplement.SmallBaseInput.restrict
#print axioms QIso.Supplement.large_alternatives
#print axioms QIso.Supplement.small_index
#print axioms QIso.Supplement.primitive_of_classification
#print axioms QIso.Supplement.automorphisms_of_generators
#print axioms QIso.Supplement.Recognition.identify
#print axioms QIso.Supplement.recognize_rows
#print axioms QIso.Supplement.Realization.generators
#print axioms QIso.Supplement.matrix_automorphisms
#print axioms QIso.Supplement.projective_law
#print axioms QIso.Supplement.projective_of_rows
#print axioms QIso.Supplement.Inputs.representations
#print axioms QIso.Supplement.Inputs.concrete
#print axioms QIso.Supplement.Inputs.colored
#print axioms QIso.Supplement.Inputs.certified
#print axioms QIso.Supplement.Inputs.groups
#print axioms QIso.Supplement.Inputs.allOrders
#print axioms QIso.Supplement.Inputs.withVerificationCounts
#print axioms QIso.Supplement.Inputs.grids
#print axioms QIso.Supplement.Inputs.range
#print axioms QIso.Supplement.Inputs.finiteColors
