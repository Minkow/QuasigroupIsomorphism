import Quasigroup.FibreMeetAppend

/-! Relabel the product probe on the register of a concatenated axis list. No second numbering or new signature on the product is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeet
open Short Schreier Glue Equiv Carry AxisLift Factors
universe u
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19500
set_option synthInstance.maxHeartbeats 350000

variable {l m : List Axis.{u}}

def relabel {X Y : Type u} (e : X ≃ Y) (q : Probe Y) : Probe X where
  left z := q.left (e z.1,e z.2)
  right z := q.right (e z.1,e z.2)
  small z := by
    rw [Nat.card_congr (e.prodCongr e)]
    exact q.small _

def tests (p : Probe (Register l)) (q : Probe (Register m)) :=
  relabel (splitR l m) (p.product q)

theorem tests_iff (p : Probe (Register l)) (q : Probe (Register m))
    (g : (space (l++m)).T) :
    (tests p q).test (evaluate (l++m) g) ↔
      p.test (evaluate l (splitT l m g).1) ∧ q.test (evaluate m (splitT l m g).2) := by
  rw [←Probe.product_iff]
  constructor
  · intro h x y
    obtain ⟨x,rfl⟩ := (splitR l m).surjective x
    obtain ⟨y,rfl⟩ := (splitR l m).surjective y
    rw [←action,←action]
    exact h x y
  · intro h x y
    simp only [tests,relabel,action]
    exact h _ _

end QIso.FibreMeet

