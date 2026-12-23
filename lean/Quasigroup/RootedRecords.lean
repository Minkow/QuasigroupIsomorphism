import Quasigroup.RecordTheorem
import Quasigroup.RecordIdentity

/-! Attaching a root prohibits an unintended permutation of the
associated data, even when two distinct roots have equivalent records. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable {Y : Type w} [MulAction G Y] [DecidableEq X] [DecidableEq Y]
    (A B : List X) (c d : X → Y)

def graph := A.map fun x => (x,c x)

omit [MulAction G X] [MulAction G Y] in
theorem graph_mem (x : X) (y : Y) :
    (x,y) ∈ (graph A c).toFinset ↔ x ∈ A ∧ c x = y := by
  simp [graph]

theorem graph_iff (g : G) :
    Maps (graph A c).toFinset (graph B d).toFinset g ↔
    Maps A.toFinset B.toFinset g ∧ ∀ x ∈ A, g • c x = d (g • x) := by
  constructor
  · intro h
    have a (x : X) (hx : x ∈ A) : g • x ∈ B ∧ d (g • x) = g • c x :=
      (graph_mem B d _ _).mp ((h _).mp ((graph_mem A c x (c x)).mpr ⟨hx,rfl⟩))
    refine ⟨fun x => ?_,fun x hx => (a x hx).2.symm⟩
    rw [List.mem_toFinset,List.mem_toFinset]
    refine ⟨fun hx => (a x hx).1,fun hy => ?_⟩
    have t := (graph_mem B d (g • x) (g • g⁻¹ • d (g • x))).mpr ⟨hy,(smul_inv_smul _ _).symm⟩
    exact ((graph_mem A c _ _).mp ((h (x,g⁻¹ • d (g • x))).mpr t)).1
  rintro ⟨a,b⟩ ⟨x,y⟩
  change (x,y) ∈ _ ↔ (g • x,g • y) ∈ (graph B d).toFinset
  rw [graph_mem,graph_mem]
  have same := a x
  rw [List.mem_toFinset,List.mem_toFinset] at same
  rw [←same]
  exact and_congr_right fun hx => by rw [←b x hx,(MulAction.injective g).eq_iff]

variable {R : Type w} (E : Relation G R) [DecidableEq E.Class] (f h : X → R)

theorem rooted (g : G) :
    Maps (graph A (fun x => E.tag 1 (f x))).toFinset
         (graph B (fun x => E.tag 1 (h x))).toFinset g ↔
    Maps A.toFinset B.toFinset g ∧ ∀ x ∈ A, E.allows (f x) (h (g • x)) g := by
  rw [graph_iff]
  exact and_congr_right fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => E.original _ _ _

theorem all_roots (all : ∀ x, x ∈ A) (g : G) :
    Maps (graph A (fun x => E.tag 1 (f x))).toFinset
         (graph A (fun x => E.tag 1 (h x))).toFinset g ↔
    ∀ x, E.allows (f x) (h (g • x)) g := by
  rw [rooted]
  exact ⟨fun t x => t.2 x (all x),
    fun t => ⟨fun x => by simp [all],fun x _ => t x⟩⟩

end QIso.Records
