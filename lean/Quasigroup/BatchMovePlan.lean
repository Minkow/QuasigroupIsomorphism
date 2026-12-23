import Quasigroup.BatchMoveChange
import Quasigroup.NameSeedInside

/-! The initial identification is obtained by pairing the two enumerated fibres. The same rule also supplies the unused rows of every local witness. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMove
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {α β δ : Type u} {P : Table α} {Q : Table β}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open Geometry Outline
variable [Fintype α] [Fintype β] {V W : Type u} [Add V] [Add W]
    {A : Profile P V} {B : Profile Q W} {D : Gate A.Root B.Root}
    {l r : ℕ} (ink : Follow.Ink δ) (i : α → δ) (j : β → δ)
    (p : Plan A B D)

def place (g : p.GroupOf) : Match A A g.2.val.1 g.2.val.2 := g.2.property

def display : Display p.base where
  send g := FibreOrder.lift (place p g) (p.base.old g)
  valid g := ⟨fun x => (FibreOrder.names (place p g) (p.base.old g) x).symm,
    fun x => FibreOrder.roots (place p g) (p.base.old g) x⟩

def left (P : Table α) := original P (sourceTag ink ∘ i)
def right (Q : Table β) (e : α ≃ β) := change (original Q (targetTag ink ∘ j)) e

variable (g : p.GroupOf)
theorem available :
    BatchAll.all p.base (left ink i P) (right ink j Q p.origin) g ↔
      p.base.feasible (Outline.source ink i) Q (Outline.target ink j) p.origin g :=
  feasible_iff (original Q (targetTag ink ∘ j)) p.origin p.base (sourceTag ink ∘ i) g

theorem valid (f : Perm α) :
    Checked p.base (left ink i P) (right ink j Q p.origin) g f ↔
      p.base.comparisons Q (Outline.source ink i) (Outline.target ink j) p.origin g f :=
  checked_iff (original Q (targetTag ink ∘ j)) p.origin p.base (sourceTag ink ∘ i) g f

end QIso.BatchMove

