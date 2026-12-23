import Quasigroup.NameSeedLoad
import Quasigroup.NameSeedIdentify

/-! Pair the root action with the independently computed name action. The old and new generating lists are concatenated via the product inclusions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
variable {V W G : Type u} [Group G] [Add V] [Add W]
    {A : Profile P V} {B : Profile Q W} {D : Gate A.Root B.Root} {m : ℕ}

structure Combined (A : Profile P V) (B : Profile Q W) (D : Gate A.Root B.Root)
    (m n : ℕ) where
  p : Plan A B D
  keys : List p.GroupOf
  all : groupOf keys = ⊤
  length : keys.length ≤ m + 6*costLog n^2

inductive Decision (A : Profile P V) (B : Profile Q W) (D : Gate A.Root B.Root) (m n : ℕ)
  | no (bad : ¬Nonempty (Plan A B D))
  | yes (ok : Combined A B D m n)

variable (s : Source G D) {t : V ≃+ W}

def combine (len : s.keys.length = m) (u : Hit A B t n) :
    Combined A B D m n := by
  let p : Plan A B D := ⟨u.d,u.g,u.match_root,s.F.root,s.root⟩
  refine ⟨p,_,AxisLift.product_all s.keys u.keys s.generated u.generated,?_⟩
  rw [List.length_append,List.length_map,List.length_map,len]
  exact Nat.add_le_add_left u.length _

theorem instance_of_plan (t : V ≃+ W) (p : Plan A B D) :
    compatible A B t (p.g.trans t.symm) := by
  have e : cross t (p.g.trans t.symm) = p.g := by
    ext x
    exact t.apply_symm_apply (p.g x)
  exact ⟨p.d,e.symm ▸ p.m⟩

def read (len : s.keys.length = m) : Answer A B t n → Decision A B D m n
  | .no bad => .no (fun ⟨p⟩ => bad _ (instance_of_plan t p))
  | .yes u => .yes (combine s len u)

end QIso.NameSeed

