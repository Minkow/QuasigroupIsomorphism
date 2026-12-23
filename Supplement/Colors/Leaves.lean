import Quasigroup.StackOutput

/-!
# Keeping the point-action data at successful leaves

A successful leaf stores its issuing vertex. Forgetting the vertex recovers
the original output list, with its order and multiplicities. In particular
the additional comparisons require no second traversal to find a witness
for a coset in the list.
-/
set_option autoImplicit false
namespace QIso.Supplement.Colors
open Stack
universe u v
variable {X : Type u} {Y : Type v} (D : Script X Y)

structure Leaf where
  vertex : X
  out : Y
  issued : D vertex = .stop (some out)

def retain (x : X) : ∀ b : Instruction X Y, D x = b → Instruction X (Leaf D)
  | .stop none, _ => .stop none
  | .stop (some y), e => .stop (some ⟨x,y,e⟩)
  | .fork k h f, _ => .fork k h f

def tagged : Script X (Leaf D) := fun x => retain D x (D x) rfl

theorem erased (n : ℕ) (x : X) :
    (collect (run (tagged D) n x)).map Leaf.out = collect (run D n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have step (b : Instruction X Y) (e : D x = b) :
        (collect ((retain D x b e).expand (run (tagged D) n))).map Leaf.out =
          collect (b.expand (run D n)) := by
      cases b with
      | stop s => cases s <;> rfl
      | fork k h f =>
        simp only [retain,Instruction.expand,collect,List.map_flatMap,ih]
    exact step (D x) rfl

theorem count (n : ℕ) (x : X) :
    (collect (run (tagged D) n x)).length ≤ (run D n x).nodes := by
  rw [←List.length_map (f := Leaf.out),erased]
  exact collect_bound _ _ _

theorem all_iff (n : ℕ) (x : X) (P : Y → Prop) :
    (∃ y ∈ collect (run D n x), P y) ↔
      ∃ y ∈ collect (run (tagged D) n x), P y.out := by
  rw [←erased D n x]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨y,h,rfl⟩,t⟩
    exact ⟨y,h,t⟩
  rintro ⟨y,h,t⟩
  exact ⟨y.out,⟨y,h,rfl⟩,t⟩

end QIso.Supplement.Colors
