import Quasigroup.PositionChoice

/-! Increasing lengths. Each new set of candidates is produced only
when all shorter lengths have failed. -/
set_option autoImplicit false
namespace QIso.Position
open Short
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {Y : ℕ → Type w} [∀ s, MulAction G (Y s)] [∀ s, DecidableEq (Y s)]
    [∀ s, Fintype (Y s)] (S : List G) (ys : ∀ s, List (Y s)) (x : X)

def tryLength (s : ℕ) : Bool := (first S (ys s) x).isSome

def scan (limit : ℕ) := (List.range (limit+1)).find? (tryLength S ys x)

theorem atLength (s : ℕ) :
    tryLength S ys x s = true ↔ ∃ y ∈ ys s, Supports S x y := by
  rw [tryLength,Option.isSome_iff_exists,success]

theorem least {n m : ℕ} (h : scan S ys x n = some m) :
    (∃ y ∈ ys m, Supports S x y) ∧ m ≤ n ∧
    ∀ s, (∃ y ∈ ys s, Supports S x y) → m ≤ s := by
  obtain ⟨ok,i,hi,r,bad⟩ := List.find?_eq_some_iff_getElem.mp h
  rw [List.getElem_range] at r
  subst i
  rw [List.length_range] at hi
  refine ⟨(atLength S ys x _).mp ok,Nat.le_of_lt_succ hi,fun s hs => ?_⟩
  by_contra! lt
  have no := bad s lt
  rw [List.getElem_range,(atLength S ys x s).mpr hs] at no
  contradiction

theorem completes {n l : ℕ} (le : l ≤ n) (good : ∃ y ∈ ys l, Supports S x y) :
    ∃ m, scan S ys x n = some m ∧ m ≤ l ∧ ∃ y ∈ ys m, Supports S x y := by
  have h : (scan S ys x n).isSome :=
    List.find?_isSome.mpr ⟨l,List.mem_range.mpr (Nat.lt_succ_of_le le),
      (atLength S ys x l).mpr good⟩
  obtain ⟨m,e⟩ := Option.isSome_iff_exists.mp h
  have t := least S ys x e
  exact ⟨m,e,t.2.2 l good,t.1⟩

theorem scans_prefix {n m : ℕ} (h : scan S ys x n = some m) :
    scan S ys x m = some m := by
  obtain ⟨a,_,b⟩ := least S ys x h
  obtain ⟨l,e,f,g⟩ := completes S ys x le_rfl a
  exact e.trans (congrArg some (le_antisymm f (b _ g)))

end QIso.Position
