import Quasigroup.RecordAlgorithm

/-! A large branch does not have to delete anything. Its new coset
encodes the matched pair, while the original membership test is unchanged. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]
variable [DecidableEq X] (T : Procedures G X) (A B : List X) (L : ℕ) (r : G) (S : List G)

theorem by_point {x : X} (m : x ∈ A) (F : X → Run G)
    (ind : ∀ y ∈ B, (reply (F y).answer).Correct
      (fun g => (point r S x y).accepts g ∧ Maps A.toFinset B.toFinset g)) :
    (reply (collect (B.map F)).answer).Correct (goal r S A.toFinset B.toFinset).accepts := by
  apply union_correct
  intro g
  constructor
  · rintro ⟨h,w⟩
    have a := List.mem_toFinset.mp ((w x).mp (List.mem_toFinset.mpr m))
    exact ⟨(F (g • x)).answer,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,a,rfl⟩,rfl⟩,
      (ind _ a _).mp ⟨⟨h,rfl⟩,w⟩⟩
  rintro ⟨_,p,h⟩
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp p
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨a,_⟩,w⟩ := (ind y my g).mpr h
  exact ⟨a,w⟩

theorem decrease {n k a b : ℕ} (step : a*k = b)
    (large : L < k) (cost : b < (L+1)^(n+1)) : a < (L+1)^n := by
  by_contra! e
  apply (not_le.mpr cost)
  rw [pow_succ,←step]
  exact Nat.mul_le_mul e large

variable [Finite G] (valid : Exact T (A.length*L)) (equal : A.toFinset.card = B.toFinset.card)
include valid equal

theorem recursion (n : ℕ) (small : Nat.card (groupOf S) < (L+1)^(n+1)) :
    (reply (search T A B L n r S).answer).Correct (goal r S A.toFinset B.toFinset).accepts := by
  induction n generalizing r S with
  | zero =>
    rw [pow_one] at small
    exact small_case T A B L r S valid equal (no_pivot A L S small)
  | succ n ih =>
    rw [search]
    cases e : pivot S L A with
    | none => exact small_case T A B L r S valid equal e
    | some x =>
      apply by_point A B r S (selected A L S e).1
      intro y _
      have ok := valid.compare r S x y
      cases c : T.compare r S x y with
      | none =>
        rw [c] at ok
        intro g
        exact ⟨fun h => (ok _).mp h.1,fun h => False.elim h⟩
      | some t =>
        obtain ⟨u,U⟩ := t
        rw [c] at ok
        obtain ⟨agree,cost⟩ := pinned A B r S ok
        exact fun g => (agree g).symm.trans (ih u U (decrease L cost (pivot_large A L S e) small) g)

omit equal in
theorem solved (n : ℕ) (small : Nat.card (groupOf S) < (L+1)^(n+1)) :
    (reply (solve T A B L r S n).answer).Correct (goal r S A.toFinset B.toFinset).accepts := by
  rw [solve]
  split
  · rename_i eq
    exact recursion T A B L r S valid eq n small
  rename_i neq
  exact Reply.rejected.mpr (fun ⟨_,_,h⟩ => neq (equal_size _ _ h))

end QIso.Records
