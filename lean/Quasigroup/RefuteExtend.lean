import Quasigroup.RefuteWrite
import Quasigroup.MillerBranches

/-! Completeness at each local step. The reader consumes exactly the producer's prefix, leaving an arbitrary continuation untouched. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)
variable [Fintype α]

omit [DecidableEq α] in
theorem conflict (u : Impossible P Q s) (a : ∀ i, i ∈ s.keys) : ¬s.consistent P Q := by
  intro t
  exact u ⟨s.perm a,fun i j => t _ (a i) _ (a j) (a _),fun _ _ => rfl⟩

def Consumed (k : ℕ) := ∀ w, read d P Q (k+1) s (write d P Q k s ++ w) = some w

variable (smaller : ∀ t : Partial α, s.keys.card < t.keys.card →
  Impossible P Q t → Consumed d P Q t k)

omit [Fintype α] in
include smaller in
theorem descend (u : Impossible P Q s) (h : x ∉ s.keys) (y : α) (w : Code α) :
    enter s (read d P Q (k+1)) h y (child s (write d P Q k) h y ++ w) = some w := by
  unfold enter child
  split
  next v =>
    apply smaller _ (Order.put_grows s h v)
    rintro ⟨g,t⟩
    exact u ⟨g,((s.add_iff P Q h v g).mp t).1⟩
  rfl

include smaller in
theorem instruction (u : Impossible P Q s) (v : s.consistent P Q)
    (i : Instruction P s.keys) (w : Code α) :
    read d P Q (k+2) s (tell d P Q s (write d P Q k) i ++ w) = some w := by
  cases i with
  | done a => exact False.elim (conflict P Q s u a v)
  | product i j a b h =>
    rw [tell,List.cons_append,read,command,if_pos ⟨a,b⟩,dif_pos h]
    exact descend d P Q s smaller u h _ _
  | root i h _ =>
    rw [tell,List.cons_append,read,command,dif_pos h]
    exact concat _ (descend d P Q s smaller u h) _

end QIso.Refute

