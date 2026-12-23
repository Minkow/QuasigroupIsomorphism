import Quasigroup.EnergyComplement

/-! A two-sided splitting identity, with no prescribed coordinates and no particular choice of complementary subgroups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] {B : Type v} [AddCommGroup B]
  (H : AddSubgroup A) {m : ℕ}

variable (f : A →+ B) (U : AddSubgroup A) (V : AddSubgroup B)

def Represents (b : B) (a : A) := a ∈ U ∧ b-f a ∈ V

theorem representative (r : f.ker ⊔ U = ⊤) (t : f.range ⊔ V = ⊤) (b : B) :
    ∃ a, Represents f U V b a := by
  obtain ⟨w,h,y,z,e⟩ := AddSubgroup.mem_sup.mp ((f.range ⊔ V).eq_top_iff'.mp t b)
  obtain ⟨x,rfl⟩ := h
  obtain ⟨u,g,a,k,l⟩ := AddSubgroup.mem_sup.mp ((f.ker ⊔ U).eq_top_iff'.mp r x)
  subst x b
  change f u = 0 at g
  exact ⟨a,k,by rwa [map_add,g,zero_add,add_sub_cancel_left]⟩

theorem unique (r : Disjoint f.ker U) (t : Disjoint f.range V)
    {b : B} {x y : A} (a : Represents f U V b x) (c : Represents f U V b y) : x = y := by
  apply sub_eq_zero.mp
  apply AddSubgroup.disjoint_def.mp r _ (U.sub_mem a.1 c.1)
  change f (x-y) = 0
  apply AddSubgroup.disjoint_def.mp t (show f (x-y) ∈ f.range from ⟨x-y,rfl⟩)
  have w := V.sub_mem c.2 a.2
  rwa [map_sub,← show b-f y-(b-f x) = f x-f y by abel]

theorem inner [Finite A] [Finite B] (s : Squarefree m)
    (k : ∀ x : A, m • x = 0) (l : ∀ x : B, m • x = 0) :
    ∃ g : B →+ A, ∀ a, f (g (f a)) = f a := by
  obtain ⟨U,r,r'⟩ := complement f.ker s k
  obtain ⟨V,t,t'⟩ := complement f.range s l
  choose g h using representative f U V r' t'
  have v (x y : B) : g (x+y) = g x + g y := by
    apply unique f U V r t (h (x+y))
    refine ⟨U.add_mem (h x).1 (h y).1,?_⟩
    rw [map_add,add_sub_add_comm]
    exact V.add_mem (h x).2 (h y).2
  refine ⟨AddMonoidHom.mk' g v,fun a => ?_⟩
  apply Eq.symm
  apply sub_eq_zero.mp
  apply AddSubgroup.disjoint_def.mp t _ (h (f a)).2
  exact f.range.sub_mem ⟨a,rfl⟩ ⟨g (f a),rfl⟩

end QIso.Energy

