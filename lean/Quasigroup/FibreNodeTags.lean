import Quasigroup.EndpointRows

/-! Represent a value at one position by the image of a fixed mark. A tag distinguishes values only inside a fixed base fiber. The marks need not separate the whole acting group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000

structure Tags (D : Extension T π) (X : Type u) where
  move : H →* Perm X
  root : I → X
  same : ∀ i a b, D.same i a b ↔ π a = π b ∧ move a (root i) = move b (root i)

namespace Tags
variable (M : Tags D X)
def tag (i : I) (h : H) := M.move h (M.root i)

theorem merge {i k : I} {a b c : H} (h : M.tag k b = M.tag i a) :
    M.tag i (c*b⁻¹*a) = M.tag k c := by
  unfold tag at *
  rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,←h,Perm.inv_apply_self]

def At (i : I) (x : X) (g : G) (h : H) := π h = g ∧ M.tag i h = x

theorem agree {i : I} {x : X} {g : G} {a b : H}
    (u : M.At i x g a) (v : M.At i x g b) : D.same i a b :=
  (M.same _ _ _).mpr ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩

theorem trans {i : I} {x : X} {g : G} {a b : H}
    (u : M.At i x g b) (h : D.same i a b) : M.At i x g a :=
  ⟨(D.same_base h).trans u.1,((M.same _ _ _).mp h).2.trans u.2⟩

def Cell (n : ℕ) (i j : I) (x y : X) (g : G) :=
  ∃ a b, M.At i x g a ∧ M.At j y g b ∧ stage (D.relation B a) n i j a b

theorem initial {i j : I} {x y : X} {g : G} (h : M.Cell B 0 i j x y g) (l : J) :
    ∃ a, M.At i x g a ∧ M.At j y g a ∧ B.ok a l := by
  obtain ⟨a,b,u,v,r⟩ := h
  obtain ⟨c,_,hc,ra,rb⟩ := r.2.2 l
  exact ⟨c,M.trans u ra,M.trans v rb,hc⟩

theorem start [Nonempty J] {i j : I} {x y : X} {g : G} :
    M.Cell B 0 i j x y g ↔ ∀ l, ∃ a, M.At i x g a ∧ M.At j y g a ∧ B.ok a l := by
  refine ⟨fun h => M.initial B h,?_⟩
  intro u
  obtain ⟨l⟩ := ‹Nonempty J›
  obtain ⟨a,p,q,_⟩ := u l
  refine ⟨a,a,p,q,rfl,rfl,fun k => ?_⟩
  obtain ⟨c,t,w,h⟩ := u k
  exact ⟨c,t.1.trans p.1.symm,h,M.agree t p,M.agree w q⟩
end Tags

end QIso.FibreNode

