import Quasigroup.EnergyInverse

/-! Project a subgroup to a graph with the same first projection. Record the vertical difference of a point from that graph. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  [Fintype A] [Fintype B] {m : ℕ}
  (H : AddSubgroup (A × B)) (S : Finset (A × B)) (v : A × B)

def horizontal (L : A →+ B) := ∀ z ∈ H, (z.1,L z.1) ∈ H

def first : H →+ A := AddMonoidHom.mk' (fun a => a.val.1) (by intros; rfl)
def second : H →+ B := AddMonoidHom.mk' (fun a => a.val.2) (by intros; rfl)

theorem slope (s : Squarefree m) (k : ∀ z : A × B, m • z = 0) :
    ∃ L : A →+ B, horizontal H L := by
  have h (x : H) : m • x = 0 := Subtype.ext (k x.val)
  have a (x : A) : m • x = 0 := congrArg Prod.fst (k (x,0))
  obtain ⟨g,e⟩ := inner (first H) s h a
  refine ⟨(second H).comp g,?_⟩
  intro z t
  have b : (g z.1).val.1 = z.1 := e ⟨z,t⟩
  have d : (z.1,(second H).comp g z.1) = (g z.1).val := Prod.ext b.symm rfl
  rw [d]
  exact (g z.1).property

variable (L : A →+ B)

def shift : A × B →+ B :=
  AddMonoidHom.mk' (fun z => z.2 - L z.1)
    (by intros; simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm])

omit [Fintype A] [Fintype B] in
theorem vertical (h : horizontal H L) {z : A × B} (t : z ∈ H) :
    ((0:A),shift L z) ∈ H := by
  have e : ((0:A),shift L z) = z-(z.1,L z.1) :=
    Prod.ext (sub_self _).symm rfl
  rw [e]
  exact H.sub_mem t (h z t)

def UniqueInputs := Set.InjOn Prod.fst (↑S : Set (A × B))

def intercepts := (cut S H v).image (shift L)

omit [Fintype A] [Fintype B] in
theorem offset (h : horizontal H L) {b : B} (c : b ∈ intercepts H S v L) :
    ((0:A),b-shift L v) ∈ H := by
  obtain ⟨w,a,rfl⟩ := mem_image.mp c
  rw [← map_sub]
  exact vertical H L h (mem_filter.mp a).2

end QIso.Energy

