import Quasigroup.FollowRecord
import Quasigroup.FollowPadding

/-! Normalize a record on the unseen complement, so that its generators carry no spurious symmetric factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}


variable {S T : Finset α} {f g : Perm α}

def clipped (S T : Finset α) (a : Guard α) : Guard α :=
  a.meet (Guard.every fun x : {x // x ∉ S} => Guard.point x.val (anchor S T x.val))

def Raw (out : Option (Answer α)) (f : Perm α) := ∃ r ∈ out.toList, Stack.represents r f

def Reads (S : Finset α) (out : Option (Answer α)) (g : Perm α) :=
  ∃ f, Raw out f ∧ ∀ x ∈ S, f x = g x

structure Pack (S : Finset α) where
  out : Option (Answer α)
  short : Tiny out
  tight : ∀ ⦃f g⦄, Raw out f → Raw out g → ∀ x ∉ S, f x = g x
  closed : Consistency.Closed {g | Reads S out g}

namespace Pack

def read (o : Pack S) : Guard α := ⟨_,o.closed⟩

omit [Fintype α] in
theorem full (o : Pack S) (e : ∀ x, x ∈ S) (g : Perm α) :
    g ∈ o.read.accepts ↔ Raw o.out g := by
  constructor
  · rintro ⟨f,h,u⟩
    have t : f = g := Equiv.ext fun x => u _ (e _)
    exact t ▸ h
  exact fun h => ⟨g,h,fun _ _ => rfl⟩

omit [Fintype α] in
theorem supported (o : Pack S) : o.read.On S := by
  rintro f g e ⟨r,m,u⟩
  exact ⟨r,m,fun x i => (u x i).trans (e x i)⟩

variable (a : Guard α) (onS : a.On S) (onto : ∀ f ∈ a.accepts, Covers S T f)
include onS onto in
omit [Fintype α] in
theorem decode {out : Option (Answer α)} (r : Represents (clipped S T a).accepts out)
    (g : Perm α) : Reads S out g ↔ g ∈ a.accepts := by
  constructor
  · rintro ⟨f,h,t⟩
    exact onS t ((r _).mpr h).1
  intro h
  let v := onto g h
  refine ⟨pad v,(r _).mp ⟨onS (fun _ i => (pad_in v i).symm) h,fun x => pad_out v x.property⟩,?_⟩
  exact fun _ i => pad_in v i

end Pack

end QIso.Follow
