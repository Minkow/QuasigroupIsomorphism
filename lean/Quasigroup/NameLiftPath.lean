import Quasigroup.NameBoardResponse

/-! The action in a transporter is affine in its parameter. Expressing the law with three parameters lets us change the representative without identifying the two sets of positions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameLift
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard
universe u v w t
variable {G : Type u} [Group G] {I J X Y Z W : Type u} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 17000
set_option synthInstance.maxHeartbeats 320000

structure Range (G : Type u) [Group G] where
  r : G
  S : List G

namespace Range
variable (b : Range G)
def has (g : G) := g ∈ coset b.r (groupOf b.S)
theorem first : b.has b.r := by
  change b.r⁻¹ * b.r ∈ groupOf b.S
  rw [inv_mul_cancel]
  exact (groupOf b.S).one_mem

def atKey (h : groupOf b.S) := b.r * h.val
theorem ok (h : groupOf b.S) : b.has (b.atKey h) :=
  mem_coset.mpr ⟨_,h.property,rfl⟩

theorem cover (g : G) (d : b.has g) : ∃ h, b.atKey h = g :=
  ⟨⟨b.r⁻¹*g,d⟩,mul_inv_cancel_left b.r g⟩

structure Way (I J : Type u) where
  map : ∀ g, b.has g → I ≃ J
  triple : ∀ {g h k l} (p : b.has g) (q : b.has h) (s : b.has k) (u : b.has l),
    l = g*h⁻¹*k → ∀ x, map l u x = map g p ((map h q).symm (map k s x))

namespace Way
variable {b} (F : b.Way I J)

def root := F.map b.r b.first

def action : MulAction (groupOf b.S) I where
  smul h x := F.root.symm (F.map (b.atKey h) (b.ok h) x)
  one_smul x := by
    have e : b.atKey 1 = b.r := mul_one _
    change F.root.symm (F.map _ (b.ok 1) x) = x
    rw [show F.map (b.atKey 1) (b.ok 1) = F.root from by unfold root; congr 1]
    exact F.root.symm_apply_apply x
  mul_smul a h x := by
    apply congrArg F.root.symm
    exact F.triple (b.ok a) b.first (b.ok h) (b.ok (a*h)) (by simp [atKey,mul_assoc]) x

theorem apply (h : groupOf b.S) (x : I) :
    letI := F.action
    F.root (h • x) = F.map (b.atKey h) (b.ok h) x :=
  F.root.apply_symm_apply _

def Good (P : (I ≃ J) → Prop) (g : G) :=
  ∃ p : b.has g, P (F.map g p)

theorem key {P : (I ≃ J) → Prop} (h : groupOf b.S) :
    F.Good P (b.atKey h) ↔ P (F.map _ (b.ok h)) :=
  ⟨fun ⟨_,m⟩ => m,fun m => ⟨_,m⟩⟩
end Way
end Range

end QIso.NameLift

