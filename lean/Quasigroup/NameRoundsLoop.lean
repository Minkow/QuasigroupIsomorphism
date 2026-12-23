import Quasigroup.NameRoundsBounds
import Quasigroup.NameRoundsRetention

/-! One call at the root and one for each extension. A failed prefix short-circuits the remaining rounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] (A : Profile P V) (B : Profile Q W) (t : V ≃+ W)
open Carry NameBoard KnownBoard Clifford
variable [Fintype V] [Fintype W] {l : List Axis.{u}}
    (a : NameBoard.Model (AddAut V) l n) (w : NameBoard.Ready n c ε)
    (law : Laws.{u} c) (h : Bounds A B n)
    (S : List (AddAut V)) (gen : groupOf S = ⊤)

def beginAt : Bill (Prefix A B t 0 n) 1 n c ε := by
  let r : Range (AddAut V) := ⟨1,S⟩
  have e : ∀ g, r.has g := by
    intro g
    change (1:AddAut V)⁻¹*g ∈ groupOf S
    rw [gen]
    exact Subgroup.mem_top _
  exact (start t r).advance a w law _ _ (seed A B t r e)
    (h.start_cap ε) (h.lhs _) (h.rhs _)

def refineOnce : Prefix A B t j n → Bill (Prefix A B t (j+1) n) 1 n c ε
  | .dead f => Bill.unit (.dead f)
  | .live _ p => (expand A B p.way).advance a w law _ _
      (next A B t p) (h.more_cap ε _) (h.lhs _) (h.rhs _)

def loop : (k : ℕ) → Bill (Prefix A B t k n) (k+1) n c ε
  | 0 => beginAt A B t a w law h S gen
  | j+1 => (loop j).attach (refineOnce A B t a w law h)

end QIso.NameRounds

