import Quasigroup.TwinPair

/-! If the subdirect product is proper, the two coordinate kernels
have central images. Only quasisimplicity of the target side is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}

namespace Pair
variable (T : Pair G A B)

def Full : Prop := ∀ a b, ∃ g, T.x g = a ∧ T.y g = b

theorem Full.flip {T : Pair G A B} (h : T.Full) : T.flip.Full := by
  intro b a
  obtain ⟨g,x,y⟩ := h a b
  exact ⟨g,y,x⟩

theorem from_kernel (h : T.y.ker.map T.x = ⊤) : T.Full := by
  intro a b
  obtain ⟨g,hg⟩ := T.right b
  obtain ⟨u,hu,x⟩ := mem_map.mp (show a * (T.x g)⁻¹ ∈ T.y.ker.map T.x by rw [h]; trivial)
  refine ⟨u*g,?_,?_⟩
  · rw [map_mul,x,inv_mul_cancel_right]
  · rw [map_mul,MonoidHom.mem_ker.mp hu,hg,one_mul]

theorem central (q : Quasi A) (h : ¬ T.Full) : T.y.ker.map T.x ≤ center A := by
  intro x hx
  by_contra nc
  exact h (T.from_kernel (q.generate ((MonoidHom.normal_ker T.y).map T.x T.left) hx nc))

def product (h : T.Full) : G ≃* A × B :=
  MulEquiv.ofBijective (T.x.prod T.y) ⟨fun _ _ e =>
    T.ext (congrArg Prod.fst e) (congrArg Prod.snd e),by
    rintro ⟨a,b⟩
    obtain ⟨g,x,y⟩ := h a b
    exact ⟨g,Prod.ext x y⟩⟩

end Pair

end QIso.Twins
