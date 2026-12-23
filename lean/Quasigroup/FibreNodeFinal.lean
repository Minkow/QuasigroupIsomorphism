import Quasigroup.FibreNodeMatrix
import Quasigroup.FixedRounds

/-! Project one surviving diagonal at each position. The diagonal target is the image of the position. Work over the actual image of the base homomorphism, also when the set of positions is empty. -/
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
variable [Fintype I] [∀ i, IsSimpleGroup (T i)] {na : ∀ i, Diagonal.Nonabelian (T i)}
namespace Route
variable (M : Route D na X)
variable {n : ℕ} {i j k l : I} {x y z : X} {g h r : G}

def last (D : Extension T π) (na : ∀ i, Diagonal.Nonabelian (T i))
    (B : Extension.Tests π J) (n : ℕ) : FibreLink.Matrix G I I where
  edge i j g := ∃ a, D.move na a i = j ∧ Link D B n i i a a g
  merge := by
    rintro i k j l g h r ⟨a,p,s⟩ ⟨b,q,t⟩ ⟨c,u,w⟩
    have v := q.trans p.symm
    exact ⟨_,by rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,←v,
      Perm.inv_apply_self,u],join B na v v s t w⟩

theorem diagonal : (last D na B n).edge i j g ↔
    ∃ x, M.owner x = j ∧ M.Cell B n i i x x g := by
  constructor
  · rintro ⟨a,e,r,s,t⟩
    exact ⟨_,(M.land i a).trans e,(M.rep B).mpr ⟨a,a,rfl,rfl,r,s,t⟩⟩
  · rintro ⟨x,p,t⟩
    obtain ⟨a,b,v,_,_⟩ := id t
    exact ⟨a,by rw [←M.land,v.2,p],v.1,v.1,M.change_lifts B v.1 v v t⟩

include na in
theorem ending (a : H) : (last D na B n).covers (π a) ↔
    ∀ i, ∃ b, stage (D.relation B a) n i i b b := by
  constructor
  · intro h i
    obtain ⟨_,b,_,e,_,w⟩ := h.1 i
    have eq : D.relation B a = D.relation B b := by unfold Extension.relation; rw [e]
    exact ⟨b,eq.symm ▸ w⟩
  · intro h
    have row (i : I) : (last D na B n).edge i (D.move na a i) (π a) := by
      obtain ⟨b,w⟩ := h i
      have eq := (D.base_at B w).1
      have e : D.relation B a = D.relation B b := by unfold Extension.relation; rw [eq]
      exact ⟨b,by rw [D.move_base na eq],eq.symm,eq.symm,e ▸ w⟩
    refine ⟨fun i => ⟨_,row i⟩,fun j => ?_⟩
    obtain ⟨i,rfl⟩ := (D.move na a).surjective j
    exact ⟨_,row i⟩
end Route

end QIso.FibreNode

