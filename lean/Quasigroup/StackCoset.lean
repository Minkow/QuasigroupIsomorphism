import Quasigroup.StackExponent
import Quasigroup.StateUnion

/-! Aggregate leaf cosets only at the root. The root can be any transporter goal. Intermediate solution sets may be arbitrary unions. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

open Schreier Glue
variable {G : Type v} [Group G] {D : Script X (G × List G)} {s : Scale} {q : X → Option (State s)}
  {F : Goal G} {P : X → G → Prop} {x : X} {n : ℕ}

def represents (r : G × List G) (g : G) := (reply (some r)).denotes g

def combine (T : Search (G × List G)) : Schreier.State G :=
  Records.join ((collect T).map some)

theorem combine_correct (T : Search (G × List G))
    (cover : ∀ g, F.accepts g ↔ ∃ y ∈ collect T, represents y g) :
    F.Matches (combine T) := by
  apply (Records.matches_iff _ _).mpr
  apply Records.union_correct
  intro g
  rw [cover]
  constructor
  · rintro ⟨t,h,k⟩
    exact ⟨some t,List.mem_map_of_mem h,k⟩
  rintro ⟨t,h,k⟩
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp h
  exact ⟨b,m,k⟩

theorem witnessed (a : G × List G) : ∃ g, represents a g :=
  ⟨a.1,mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩⟩

structure Correct (D : Script X (G × List G)) (q : X → Option (State s))
    (P : X → G → Prop) (x : X) (F : Goal G) : Prop where
  price : Legal D q
  fresh : q x = none
  local_eq : Exact D represents P
  spec : ∀ g, F.accepts g ↔ P x g

namespace Correct

theorem result (H : Correct D q P x F) (e : cap s < n) :
    F.Matches (combine (run D n x)) :=
  combine_correct _ fun g => (H.spec g).trans (H.price.correct H.fresh H.local_eq e g)

theorem rejects (H : Correct D q P x F) (e : cap s < n) :
    (run D n x).empty = true ↔ ¬∃ g, F.accepts g := by
  have z : weight (q x) < n := by simpa only [H.fresh,weight] using e
  have u := H.price.sized.reject H.local_eq z witnessed
  exact u.trans (not_congr (exists_congr fun g => (H.spec g).symm))

end Correct

end QIso.Stack

