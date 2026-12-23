import Quasigroup.SweepCollapse
import Quasigroup.ProductScan

/-! A partial bijection represented by a motion of the old coset. The state always consists of the original group elements. Only the finite set on which they act changes. -/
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

structure Run (G : Type u) [Group G] (A B : Set α) where
  out : State G
  map : Motion out ↥A ↥B

namespace Run
variable (D : Run G A B) (P Q : Table α) (m : G → List G → Bool)
  (ok : ∀ g A, m g A = true ↔ g ∈ groupOf A)

def Reads (f : Perm α) := ∃ g, ∃ h : Has D.out g, ∀ x : ↥A, (D.map.act g h x).val = f x.val

omit [Fintype α] in
theorem onto (h : D.Reads f) : f '' A = B := by
  obtain ⟨g,u,t⟩ := h
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [← t ⟨x,hx⟩]
    exact (D.map.act g u _).property
  intro y hy
  obtain ⟨x,v⟩ := (D.map.act g u).surjective ⟨y,hy⟩
  exact ⟨x.val,x.property,(t x).symm.trans (congrArg Subtype.val v)⟩

def step : Run G (more P A) (more Q B) where
  out := D.map.letters.reduce (read P id) (read Q id) m
  map := D.map.letters.update (read P id) (read Q id) m ok

theorem pre (g : G) (h : Has (D.step P Q m ok).out g) : Has D.out g :=
  D.map.letters.keeps (read P id) (read Q id) m ok g h

theorem compute (g : G) (h : Has (D.step P Q m ok).out g) (a : Letter A) :
    ((D.step P Q m ok).map.act g h (tag (read P id) a)).val =
      read Q id (D.map.letters.act g (D.pre P Q m ok g h) a) :=
  congrArg Subtype.val
    ((D.map.letters.passed (read P id) (read Q id) m ok g h).eval a)

end Run

end QIso.Sweep

