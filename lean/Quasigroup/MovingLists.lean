import Quasigroup.PointAction
import Quasigroup.TestDifference

/-! The ternary law of the cross-table comparisons follows from
composition on generated subquasigroups. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Active Equiv Finset
universe u v w t s r
variable {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {G : Type v} [Group G] {H : Type w} [Group H] {π : H →* G}
    {K : V.Names → Type t} [∀ i, Group (K i)] {D : Extension K π}

namespace PointAction
variable (W : PointAction D)

variable {β : Type s} {Q : Table β} {σ : Type r} {τ : Type*} {arity : σ → ℕ}
    (c : Paint α arity τ) (d : Paint β arity τ) (e : α ≃ β)

omit [Fintype α] in
theorem old_iff (h : H) (x : α) : W.perm h x ∈ V.H.S ↔ x ∈ V.H.S := by
  rw [← V.at_zero,← V.at_zero,W.transport]
  exact ⟨fun hx => (W.names.ρ (π h)).injective (hx.trans (W.names.zero _).symm),
    fun hx => hx.symm ▸ W.names.zero _⟩

theorem row_image (h : H) (J : V.Strip a) :
    W.perm h '' V.row J.val = V.row (W.names.lists a (π h) J).val := by
  ext y
  obtain ⟨x,rfl⟩ := (W.perm h).surjective y
  have eq : W.perm h x ∈ W.perm h '' V.row J.val ↔ x ∈ V.row J.val :=
    ⟨fun ⟨_,t,e⟩ => (W.perm h).injective e ▸ t,Set.mem_image_of_mem _⟩
  rw [eq,in_scope,in_scope]
  exact or_congr (W.old_iff h x).symm (by rw [W.transport,W.names.member])

theorem stable (x : ∀ i, K i) (J : V.Strip a) :
    W.perm (D.shift x) '' V.row J.val = V.row J.val := by
  rw [W.row_image,D.projected,map_one,Perm.one_apply]

def tests (Q : Table β) (a : ℕ) : Extension.Tests π (V.Strip a) where
  perm := (W.names.lists a).comp π
  base := fun h => congrArg (W.names.lists a) h
  ok g j := Test P Q c d ((W.perm g).trans e) (V.row j.val)
  merge p q r l j eq hp hq hr := by
    haveI : Nonempty α := ⟨V.H.present.choose⟩
    have same : ((W.perm q).trans e) '' V.row l.val =
        ((W.perm r).trans e) '' V.row j.val := by
      change W.names.lists a (π q) l = W.names.lists a (π r) j at eq
      rw [Test.image,Test.image,W.row_image,W.row_image,eq]
    apply (Test.triple same hp hq hr).congr
    intro x _
    simp only [Equiv.trans_apply,Equiv.symm_trans_apply,Equiv.symm_apply_apply,
      map_mul,map_inv,Perm.mul_apply]
    rfl

end PointAction
end QIso.Glue.Family
