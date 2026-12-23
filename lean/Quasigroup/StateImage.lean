import Quasigroup.SiftProjection

/-! Map a representative and its entire generating list through a
homomorphism. The formula covers noninjective images as well. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {C : Type v} [Group C] {S : List G}
  {f : G →* C}

def push (π : G →* C) (s : State G) : State C :=
  s.map fun t => (π t.1,t.2.map π)

theorem push_iff (π : G →* C) (s : State G) (y : C) :
    (reply (push π s)).denotes y ↔ ∃ x, (reply s).denotes x ∧ π x = y := by
  match s with
  | none => exact ⟨False.elim,fun ⟨_,h,_⟩ => h⟩
  | some (u,T) =>
    change (π u)⁻¹*y ∈ groupOf (T.map π) ↔ ∃ x, x ∈ coset u (groupOf T) ∧ π x = y
    rw [project,Subgroup.mem_map]
    constructor
    · rintro ⟨t,h,e⟩
      exact ⟨u*t,mem_coset.mpr ⟨t,h,rfl⟩,by rw [map_mul,e,mul_inv_cancel_left]⟩
    rintro ⟨x,h,rfl⟩
    exact ⟨u⁻¹*x,h,by rw [map_mul,map_inv]⟩

theorem push_subtype {N : Subgroup G} (s : State N) (P : G → Prop)
    (h : (reply s).Correct (fun n => P n.val)) :
    (reply (push N.subtype s)).Correct (fun g => g ∈ N ∧ P g) := by
  intro g
  rw [push_iff]
  exact ⟨fun q => ⟨⟨_,q.1⟩,(h _).mp q.2,rfl⟩,fun ⟨n,a,e⟩ => e ▸
    (show n.val ∈ N ∧ P n.val from ⟨n.property,(h n).mpr a⟩)⟩

theorem member_subtype {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S) (N : Subgroup G)
    (g : N) (T : List N) :
    member g.val (T.map N.subtype) = true ↔ g ∈ groupOf T := by
  rw [ok,project,Subgroup.mem_map]
  exact ⟨fun ⟨x,h,e⟩ => Subtype.ext e ▸ h,fun h => ⟨g,h,rfl⟩⟩

end QIso.Sims
