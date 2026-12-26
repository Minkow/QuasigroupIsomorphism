import Supplement.Index.TwoCopies
import Supplement.ProjectiveLine.Direct

/-!
# A lower bound for faithful actions in dimension two

Transfer the two elementary families on a projective line to any
faithful permutation action, then double the translation action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index
open Module Subgroup Recognition Realization ProjectiveLine
universe u v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {X : Type u}

variable [Finite K] [Finite V] (dim : finrank K V = 2) (large : 3 < Nat.card K)
  {G : Type v} [Group G] (B : Cover (Special K V) G)

include dim large in
theorem affine_relations (faith : Function.Injective (ordinaryAction B)) :
    ∃ T : K → G, T 0 = 1 ∧ (∀ a b, T (a+b) = T a * T b) ∧ T 1 ≠ 1 ∧
      ∀ c : K, c ≠ 0 → ∃ g, ∀ t, g * T t = T (c^2*t) * g := by
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  obtain ⟨x,n⟩ := exists_ne (0 : V)
  obtain ⟨y,l⟩ := outside (U := K ∙ x) (by rw [finrank_span_singleton n,dim]; decide)
  let C : Chart K V := ⟨x,y,n,l⟩
  let L := ordinaryAction B
  have ext {u v : G} (k : L u C.infinity = L v C.infinity)
      (m : ∀ s, L u (C.point s) = L v (C.point s)) : u = v := by
    apply faith
    apply Equiv.ext
    intro X
    by_cases p : X = C.infinity
    · exact p.symm ▸ k
    obtain ⟨s,rfl⟩ := C.finite_point dim p
    exact m s
  choose T ht h using C.translation B large
  unfold L at ext
  refine ⟨T,ext ?_ ?_,fun a b => ext ?_ ?_,?_,?_⟩
  · rw [ht,map_one]; rfl
  · intro s
    rw [h,add_zero,map_one]; rfl
  · rw [ht,map_mul,Equiv.Perm.mul_apply,ht,ht]
  · intro s
    rw [h,map_mul,Equiv.Perm.mul_apply,h,h,add_assoc,add_comm b a]
  · intro t
    have e := h 1 0
    rw [t,map_one,Equiv.Perm.one_apply,zero_add] at e
    exact zero_ne_one (C.injective e)
  intro c m
  obtain ⟨g,k,r⟩ := C.square B large m
  refine ⟨g,fun t => ext ?_ ?_⟩
  · rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ht,k,ht]
  intro s
  rw [map_mul,map_mul,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,h,r,r,h,mul_add]

include dim large in
theorem line_lower [Finite X] (π : LinearQuotient K V →* Equiv.Perm X)
    (k : Function.Injective π) : Nat.card K ≤ 2 * Nat.card X := by
  have sep : Separates (Special K V) := ProjectiveLine.separate large
  let C := centralCover sep (MulEquiv.refl (LinearQuotient K V))
  obtain ⟨T,z,h,n,s⟩ := affine_relations dim large C (faithful_lines sep _)
  letI : AddAction K X := {
    vadd a x := π (T a) x
    zero_vadd x := by change π (T 0) x = x; rw [z,map_one]; rfl
    add_vadd a b x := by
      change π (T (a+b)) x = π (T a) (π (T b) x)
      rw [h,map_mul]; rfl }
  have mv : ∃ x : X, (1 : K) +ᵥ x ≠ x := by
    by_contra! q
    exact n (k ((Equiv.ext q : π (T 1) = 1).trans (map_one _).symm))
  obtain ⟨x,u⟩ := mv
  apply Linear.two_copies u
  intro c a
  obtain ⟨g,t⟩ := s c a
  refine ⟨π g,fun b v => ?_⟩
  have r := congrArg π (t b)
  rw [map_mul,map_mul] at r
  exact DFunLike.congr_fun r v

end QIso.Supplement.Index
