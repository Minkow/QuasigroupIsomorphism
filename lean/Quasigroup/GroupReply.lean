import Mathlib.Algebra.Group.Subgroup.Map
import Quasigroup.Merge

/-! Results of group subproblems. Generator sets live on finite
groups in the applications. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Glue
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H]

inductive Reply (G : Type u)
  | no
  | yes (r : G) (generators : Set G)

namespace Reply

def denotes : Reply G → G → Prop
  | .no, _ => False
  | .yes r S, g => g ∈ coset r (Subgroup.closure S)

def Correct (w : Reply G) (P : G → Prop) := ∀ g, P g ↔ w.denotes g

theorem rejected {P : G → Prop} : Reply.no.Correct P ↔ ¬∃ g, P g :=
  ⟨fun h ⟨g,hg⟩ => (h g).mp hg,fun h g => ⟨fun hg => h ⟨g,hg⟩,False.elim⟩⟩

theorem contains {r : G} {S : Set G} {P : G → Prop} (h : (yes r S).Correct P) : P r :=
  (h r).mpr (mem_coset.mpr ⟨_,Subgroup.one_mem _,mul_one _⟩)

def send (ρ : G →* H) (a : H) : Reply G → Reply H
  | .no => .no
  | .yes r S => .yes (a * ρ r) (ρ '' S)

theorem Correct.send {P : G → Prop} {Q : H → Prop} {w : Reply G} (h : w.Correct P)
    (ρ : G →* H) (a : H) (cover : ∀ g, Q g ↔ ∃ x, a*ρ x = g ∧ P x) :
    (w.send ρ a).Correct Q := by
  intro g
  rw [cover]
  cases w with
  | no =>
    exact ⟨fun ⟨x,_,hx⟩ => (h x).mp hx,False.elim⟩
  | yes r S =>
    change _ ↔ g ∈ coset (a*ρ r) (Subgroup.closure (ρ '' S))
    rw [← MonoidHom.map_closure,mem_coset]
    constructor
    · rintro ⟨x,rfl,hx⟩
      obtain ⟨y,hy,rfl⟩ := mem_coset.mp ((h x).mp hx)
      exact ⟨_,Subgroup.mem_map_of_mem _ hy,by rw [map_mul,mul_assoc]⟩
    rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨r*y,by rw [map_mul,mul_assoc],(h _).mpr (mem_coset.mpr ⟨_,hy,rfl⟩)⟩

end Reply
end QIso.Glue
