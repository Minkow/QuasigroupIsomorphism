import Quasigroup.PassRename

/-! A failed gap test gives an explicit expression involving only
a short tuple of names. The same expression can be evaluated on
the target without knowing an isomorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Probe
open Finset Prefix Updates
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}

inductive Recipe (A : Finset X) (b C : ℕ)
  | output (S : Finset X)
  | trace (S : Finset X) (x : X)
  | terminal (d : Catalogue.Index A (Kind b C))

namespace Recipe

def support : Recipe A b C → Finset X
  | .output S => S
  | .trace S x => insert x S
  | .terminal d => (d.2.1.toFinset ∪ d.2.2.toFinset).image Subtype.val

def push (B : Finset Y) (p : X → Y) (L : List (↥A)) :=
  L.filterMap fun a => if h : p a.val ∈ B then some (⟨p a.val,h⟩ : ↥B) else none

def rename (B : Finset Y) (p : X → Y) : Recipe A b C → Recipe B b C
  | .output S => .output (S.image p)
  | .trace S x => .trace (S.image p) (p x)
  | .terminal d => .terminal (d.1,push B p d.2.1,push B p d.2.2)

omit [DecidableEq X] in
theorem push_eq (w : Marked A B) (L : List (↥A)) (p : X → Y)
    (ok : ∀ a ∈ L, p a.val = w.e a.val) :
    push B p L = L.map w.sub := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h : p a.val ∈ B := (ok a List.mem_cons_self).symm ▸ (w.mem _).mp a.property
    have e : (⟨p a.val,h⟩ : ↥B) = w.sub a := Subtype.ext (ok a List.mem_cons_self)
    change List.filterMap _ (a::L) = _
    rw [List.filterMap_cons,dif_pos h]
    exact congrArg₂ List.cons e (ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)))

omit [DecidableEq X] in
theorem terminal_eq (w : Marked A B) (d : Catalogue.Index A (Kind b C)) :
    rename B w.e (.terminal d) = .terminal (w.index d) := by
  rw [rename,push_eq w _ _ (fun _ _ => rfl),push_eq w _ _ (fun _ _ => rfl)]
  rfl

theorem same (w : Marked A B) (p : X → Y) (D : Recipe A b C)
    (e : ∀ a ∈ D.support, p a = w.e a) : D.rename B p = D.rename B w.e := by
  cases D with
  | output S => exact congrArg Recipe.output (image_congr (s := S) e)
  | trace S x =>
    have h : ∀ a ∈ S, p a = w.e a := fun a ha => e a (mem_insert_of_mem ha)
    rw [rename,rename,image_congr h,e x (mem_insert_self _ _)]
  | terminal d =>
    rw [terminal_eq w,rename,push_eq w,push_eq w]
    · rfl
    · exact fun a ha => e _ (mem_image_of_mem _ (mem_union_right _ (List.mem_toFinset.mpr ha)))
    exact fun a ha => e _ (mem_image_of_mem _ (mem_union_left _ (List.mem_toFinset.mpr ha)))

variable [Fintype X] [Fintype Y]

def data (A : Finset X) (k b C s i : ℕ) (z : X) (g : X → X → Finset X) :=
  ((tests A k b C s).machine C s z g).run A C s i

def read (k s i : ℕ) (z : X) (g : X → X → Finset X) : Recipe A b C → Finset X
  | .output S => data A k b C s (i+1) z g S
  | .trace S x => traceFiber A (data A k b C s i z g) S x
  | .terminal d => ((tests A k b C s).field C (data A k b C s i z g) d).image Subtype.val

theorem images {w : Marked A B} {z : X} {z' : Y} {t : X → X → Finset X}
    {t' : Y → Y → Finset Y} (a : w.Aligned z z' t t') (fit : b+3 ≤ s)
    (k i : ℕ) (D : Recipe A b C) :
    (D.read k s i z t).image w.e = (D.rename B w.e).read k s i z' t' := by
  have r : w.Related (data A k b C s i z t) (data B k b C s i z' t') := a.run fit k C i
  cases D with
  | output S => exact a.run fit k C (i+1) S
  | trace S x => exact r.fibre S x
  | terminal d =>
    rw [terminal_eq,read,read,← w.sub_image,Marked.field_eq r]

end Recipe
end QIso.Geometry.Probe
