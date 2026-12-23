import Quasigroup.SweepFaithful
import Quasigroup.SweepAttach

/-! Normalization on the complementary points preserves a faithful parameter action. The passage to a fresh table of generators never increases the available group. -/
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
variable (D : Run (Perm α) A B)
variable {J : Type t} [Group J]

def Good (J : Type t) [Group J] := D.map.Separates ∧ Based J D.out

namespace Good
variable {D : Run (Perm α) A B}

omit [Fintype α] in
theorem load_of {s : State (Perm α)} (range : ∀ g, Has s g → g '' A = B)
    (u : Based J s)
    (v : ∀ f g, Has s f → Has s g → ∀ x ∉ A, f x = g x) :
    (load s range).Good J := by
  refine ⟨?_,u⟩
  intro f g h i eq
  ext x
  by_cases a : x ∈ A
  · exact congrArg Subtype.val (eq ⟨x,a⟩)
  exact v _ _ h i _ a

omit [Fintype α] in
theorem original {o : Sheet H K} {L : List (Perm α)}
    (h : o.data.out = some (f,L)) : (fromSheet o).Good (groupOf L) := by
  apply load_of
  · rw [h]
    exact Based.initial _ _
  exact fun _ _ u v => o.data.tight ((raw _ _).mp u) ((raw _ _).mp v)

omit [Fintype α] in
theorem cast {A' B' : Set α} (r : D.Good J) (a : A = A') (b : B = B') :
    (D.changeSets a b).Good J := by
  subst A' B'
  exact r

theorem store {M : Run (Perm α) (S : Set α) (T : Set α)} (r : M.Good J) :
    M.store.Good J := by
  apply load_of _ (M.map.write_based r.1 r.2)
  intro f g u v x i
  exact ((M.map.write_iff _).mp u).2 x i |>.trans (((M.map.write_iff _).mp v).2 x i).symm

theorem reset (r : D.Good J) : D.reset.Good J :=
  ((r.cast _ _).store).cast _ _

end Good

end Run

end QIso.Sweep

