import Quasigroup.LayerPass
import Quasigroup.AbelianSection

/-! Input of one step in the normal series. Pairwise coprimality
and a bound on the sum are enough for the correctness argument. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

open NormalSection

structure LayerData (H N : Subgroup G) (e : ℕ) where
  den : H.Normal
  num : N.Normal
  K : Type
  indexing : Fintype K
  m : K → ℕ
  positive : ∀ i, 0 < m i
  coprime : Pairwise fun i j => (m i).Coprime (m j)
  abelian : Abelian H N (∏ k, m k)
  size : ∑ k, m k ≤ e
  elements : List N
  gen : groupOf elements = ⊤

attribute [instance] LayerData.indexing

namespace LayerData
variable (a : LayerData H N e)

theorem orders : NeZero (∏ k, a.m k) :=
  ⟨(Finset.prod_pos (fun i _ => a.positive i)).ne'⟩

theorem price : ∑ k, Nat.card (ZMod (a.m k)) ≤ e := by
  convert a.size using 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  haveI : NeZero (a.m i) := ⟨(a.positive i).ne'⟩
  rw [Nat.card_eq_fintype_card,ZMod.card]

variable [Finite G]

def eliminate (member : G → List G → Bool) (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (b : Board G) (k : b.Fixed H) :
    Pass b N e := by
  letI := a.den
  letI := a.num
  letI := a.orders
  letI : ∀ i, NeZero (a.m i) := fun i => ⟨(a.positive i).ne'⟩
  letI := a.abelian.comm
  letI := a.abelian.module
  letI := translate H N (X := b.X) k
  exact b.pass (a.abelian.represents (X := b.X) k) (CRT.system a.m a.coprime)
    (b.code _) member ok a.elements a.gen a.price

end LayerData

end Board
end QIso.Shifts
