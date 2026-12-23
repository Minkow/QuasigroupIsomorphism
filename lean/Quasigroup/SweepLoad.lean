import Quasigroup.SweepExport

/-! Load a normalized partial coset as a fresh action on actual points. The ternary law follows from ambient composition before and after restriction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
namespace Run
variable {v : State (Perm α)} {g : Perm α}

variable (v : State (Perm α)) (range : ∀ g, Has v g → g '' A = B)

def actOn (f : Perm α) (e : f '' A = B) : ↥A ≃ ↥B :=
  Set.BijOn.equiv f (e ▸ f.bijOn_image)

def load : Run (Perm α) A B where
  out := v
  map := {
    act g h := actOn g (range g h)
    triple := by
      intro a b c d u v w t e x y h
      have i : c x.val = b y.val := congrArg Subtype.val h
      apply Subtype.ext
      change d x.val = a y.val
      rw [← e,Perm.mul_apply,Perm.mul_apply,i,Perm.inv_apply_self] }

omit [Fintype α] in
theorem load_iff (f : Perm α) :
    (load v range).Reads f ↔ ∃ g, Has v g ∧ ∀ x ∈ A, g x = f x := by
  constructor
  · rintro ⟨g,h,t⟩
    exact ⟨g,h,fun x i => t ⟨x,i⟩⟩
  rintro ⟨g,h,t⟩
  exact ⟨g,h,fun x => t x.val x.property⟩

omit [Fintype α] in
theorem raw (g : Perm α) : Has v g ↔ Raw v g := by
  cases v with
  | none => simp [Has,reply,Raw,Reply.denotes]
  | some z =>
    simp only [Raw,Option.toList_some,List.mem_singleton,exists_eq_left]
    rfl

variable (o : Sheet H K)

def fromSheet : Run (Perm α) (H.S : Set α) (K.S : Set α) :=
  load o.data.out fun f h => (o.check f ⟨f,(raw _ _).mp h,fun _ _ => rfl⟩).range

omit [Fintype α] in
theorem fromSheet_iff (f : Perm α) : (fromSheet o).Reads f ↔ f ∈ o.data.read.accepts := by
  rw [fromSheet,load_iff]
  exact exists_congr fun _ => and_congr (raw _ _) Iff.rfl

end Run

end QIso.Sweep

