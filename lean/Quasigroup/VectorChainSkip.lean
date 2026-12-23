import Quasigroup.VectorChainFrame

/-! Skip a layer if every numerator generator fixes every current point. The same board, cached comparison routine and entire answer pass through unchanged. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000
open Glue Schreier
variable {e t i j : ℕ} {A : Stage G}

def silent (A : Stage G) (S : List G) : Bool :=
  letI := A.order.dec
  S.all fun g => A.order.entries.all fun x => decide (g • x = x)

theorem silent_iff (A : Stage G) (gen : groupOf S = N) :
    silent A S = true ↔ A.board.Fixed N := by
  letI := A.order.dec
  subst N
  simp only [silent,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h g m x
    have a : groupOf S ≤ stabilizes x :=
      (Subgroup.closure_le _).mpr fun s e => h s e x (A.order.all x)
    exact a m
  · intro h g m x _
    exact h _ (Subgroup.subset_closure m) x

def skip (A : Stage G) (h : A.board.Fixed N) (f : (A.board.X → ℕ) → G → Bool)
    (good : f = A.equal) : Frame A N e 1 :=
  Frame.link ⟨A.board,h,Nat.le_add_right _ _,PUnit,PUnit.unit,fun _ x => x⟩
    A.order f good (fun _ u => u)

end QIso.VectorChain

