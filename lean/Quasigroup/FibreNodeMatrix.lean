import Quasigroup.FibreNodeCells
import Quasigroup.FibreLinkMatrix

/-! A row and column of the update matrix name the source and target middle positions. Closure holds for different marks there, since each of the three inputs already uses a common lift across its own two halves. -/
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

theorem via_merge {a b c d : I} (s : M.Via B n i j x y a b g)
    (t : M.Via B n i j x y c b h) (u : M.Via B n i j x y c d r) :
    M.Via B n i j x y a d (r*h⁻¹*g) := by
  obtain ⟨a₁,b₁,e₁,p₁,q₁,w₁,f₁,g₁⟩ := (M.paired B).mp s
  obtain ⟨a₂,b₂,e₂,p₂,q₂,w₂,f₂,g₂⟩ := (M.paired B).mp t
  obtain ⟨a₃,b₃,e₃,p₃,q₃,w₃,f₃,g₃⟩ := (M.paired B).mp u
  have w := w₂.trans w₁.symm
  refine (M.paired B).mpr ⟨_,_,_,M.compose p₁ p₂ p₃,M.compose q₁ q₂ q₃,?_,
    join B na (M.aligned p₂ p₁) w f₁ f₂ f₃,join B na w (M.aligned q₂ q₁) g₁ g₂ g₃⟩
  rw [map_mul,map_mul,map_inv,Perm.mul_apply,Perm.mul_apply,←w,Perm.inv_apply_self,w₃]

def matrix (n : ℕ) (i j : I) (x y : X) : FibreLink.Matrix G I I where
  edge k l g := M.Cell B n i j x y g ∧ M.Via B n i j x y k l g
  merge s t u := ⟨M.closed B s.1 t.1 u.1,M.via_merge B s.2 t.2 u.2⟩

theorem next : (M.matrix B n i j x y).covers g ↔ M.Cell B (n+1) i j x y g := by
  rw [M.update B]
  constructor
  · intro h
    refine ⟨let ⟨_,e⟩ := h.1 i; e.1,fun k => ?_⟩
    obtain ⟨l,_,z,_,e⟩ := h.1 k
    exact ⟨z,e⟩
  · rintro ⟨s,t⟩
    obtain ⟨a,b,u,_,_⟩ := id s
    have v (k : I) : M.Via B n i j x y k (D.move na a k) g := by
      obtain ⟨z,p,q⟩ := t k
      have f := (M.rep B).mp p
      obtain ⟨c,d,v,w,r⟩ := f
      exact ⟨z,by rw [←w,M.land,D.move_base na (r.2.1.trans u.1.symm)],p,q⟩
    refine ⟨fun k => ⟨_,s,v k⟩,fun l => ?_⟩
    obtain ⟨k,rfl⟩ := (D.move na a).surjective l
    exact ⟨k,s,v k⟩
end Route

end QIso.FibreNode

