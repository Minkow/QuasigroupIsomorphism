import Quasigroup.CarryCap

/-! Use the stored representative and the subgroup it generates with its attached list. The action is faithful on the visible points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {o : Sheet H K} {v : Sheet H' K'} {f g : Perm α}

structure Hit (o : Sheet H K) where
  r : Perm α
  L : List (Perm α)
  record : o.data.out = some (r,L)

namespace Hit
variable (a : Hit o)
def group := Short.groupOf a.L

omit [Fintype α]

theorem moves (h : f ∈ a.group) (x : α) : f x ∈ H.S ↔ x ∈ H.S :=
  o.motion a.record ⟨f,h⟩ x

theorem outside (h : f ∈ a.group) (x : α) (i : x ∉ H.S) : f x = x :=
  o.unmoved a.record ⟨f,h⟩ x i

theorem product (h : f ∈ a.group) (x : α) (i : x ∈ H.S) (y : α) (j : y ∈ H.S) :
    f (P.mul x y) = P.mul (f x) (f y) := o.auto a.record ⟨f,h⟩ x i y j

theorem unique (s : f ∈ a.group) (t : g ∈ a.group) (e : Set.EqOn f g ↑H.S) : f = g := by
  ext x
  by_cases i : x ∈ H.S
  · exact e i
  rw [a.outside s x i,a.outside t x i]

theorem allows (h : f ∈ a.group) : a.r * f ∈ o.data.read.accepts :=
  ⟨_,o.raw a.record ⟨f,h⟩,fun _ _ => rfl⟩

theorem base : a.r ∈ o.data.read.accepts := by simpa using a.allows a.group.one_mem

theorem read_iff (f : Perm α) :
    f ∈ o.data.read.accepts ↔ ∃ p ∈ a.group, ∀ x ∈ H.S, a.r (p x) = f x := by
  constructor
  · rintro ⟨p,⟨y,m,u⟩,v⟩
    rw [a.record,Option.toList_some,List.mem_singleton] at m
    subst y
    obtain ⟨q,i,rfl⟩ := mem_coset.mp u
    exact ⟨q,i,v⟩
  rintro ⟨p,i,c⟩
  exact o.inside (f := a.r*p) c (a.allows i)

end Hit

end QIso.Carry

