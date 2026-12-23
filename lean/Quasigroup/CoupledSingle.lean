import Quasigroup.CoupledMask

/-! Merge the cosets for all possible actions of the left
coordinate on one orbit. Inside a coset the right coordinate
is still restricted by the entire current subgroup. -/
set_option autoImplicit false
namespace QIso.Coupled
open Short Schreier Glue
universe u v w z r t
variable {G : Type u} [Group G] {F : Type v} [Group F] {C : Type w} [Group C]
  {Y : Type z} [MulAction G Y] [MulAction F Y] [MulAction C Y]
  {A : Type r}

theorem atomic_goal {X : Type t} [DecidableEq X] [MulAction G X]
    {P : X → G → Prop} (task : Soluble.Local P) (r : G) (S : List G)
    (x : X) (fix : ∀ g ∈ groupOf S, g • x = x) (a b c : G)
    (ha : a ∈ coset r (groupOf S) ∧ P x a) (hb : b ∈ coset r (groupOf S) ∧ P x b)
    (hc : c ∈ coset r (groupOf S) ∧ P x c) :
    a*b⁻¹*c ∈ coset r (groupOf S) ∧ P x (a*b⁻¹*c) := by
  have inv : Soluble.Invariant S [x].toFinset := by
    intro g m y n
    have k := List.mem_singleton.mp (List.mem_toFinset.mp n)
    rw [k,fix _ m]
    exact List.mem_toFinset.mpr (.head _)
  have t (u : G) (h : u ∈ coset r (groupOf S) ∧ P x u) :
      Soluble.GoalAt P r S [x] u :=
    ⟨h.1,fun y m => (List.mem_singleton.mp m).symm ▸ h.2⟩
  have k := Soluble.compose task inv r a b c (t _ ha) (t _ hb) (t _ hc)
  exact ⟨k.1,k.2 x (.head _)⟩

namespace Data
variable (d : Data G F C Y) (m : Methods G C Y A)
  [Fintype Y] [DecidableEq Y] (c e : Y → A)

def atom (r : G) (S : List G) (x : d.Label) :=
  Records.join ((d.reps x S).map fun t => d.branch x m c e (r*t) (d.ker x S))

theorem single (valid : Valid m d.right) :
    Soluble.Single (d.agree c e) (d.atom m c e) := by
  intro r S x fix
  let W := fun g => g ∈ coset r (groupOf S) ∧ d.agree c e x g
  let goal := Soluble.ternary W (atomic_goal (d.local_task c e) r S x fix)
  have eq := d.kernel x fix
  have sub : groupOf (d.ker x S) ≤ groupOf S := eq.le.trans inf_le_left
  have b := fun t => d.correct_branch x m c e valid (r*t) (d.ker x S)
    (eq.le.trans inf_le_right)
  obtain ⟨f,l⟩ := d.tour_complete x fix
  refine Records.union_correct goal _ ?_
  intro g
  constructor
  · rintro ⟨h,a⟩
    obtain ⟨t,n,k⟩ := factor (d.test_iff x) f l (show r⁻¹*g ∈ groupOf S from h)
    refine ⟨_,List.mem_map.mpr ⟨_,n,rfl⟩,(b t g).mp ⟨?_,a⟩⟩
    change (r*t)⁻¹*g ∈ groupOf (d.ker x S)
    rw [mul_inv_rev,mul_assoc]
    exact k
  rintro ⟨s,n,p⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp n
  obtain ⟨k,a⟩ := (b t g).mpr p
  obtain ⟨u,hu,rfl⟩ := mem_coset.mp k
  exact ⟨mem_coset.mpr ⟨_,(groupOf S).mul_mem (f.inside _ ht) (sub hu),
    (mul_assoc _ _ _).symm⟩,a⟩

end Data
end QIso.Coupled
