import Quasigroup.FollowMotions

/-! The bound for every intermediate subgroup uses the order of the visible table, independently of the size of its complement. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
variable {H' : Stage P} {K' : Stage Q} {f g : Perm α}
namespace Sheet
variable (b : Sheet H K)

open Short
variable {r : Perm α} {L : List (Perm α)}
  (h : b.data.out = some (r,L))

def action : groupOf L →* Perm ↥H.S where
  toFun u := u.val.subtypePerm (p := (· ∈ H.S)) (b.motion h u)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

omit [Fintype α] in
theorem faithful : Function.Injective (b.action h) := by
  intro u v e
  apply Subtype.ext
  apply Equiv.ext
  intro x
  by_cases i : x ∈ H.S
  · exact congrArg Subtype.val (Equiv.congr_fun e ⟨x,i⟩)
  rw [b.unmoved h u _ i,b.unmoved h v _ i]

theorem automorphisms : (b.action h).range ≤ (P.restrict H.closed).aut := by
  rintro _ ⟨u,rfl⟩ x y
  exact Subtype.ext (b.auto h u _ x.property _ y.property)

include h

theorem mass {l : ℕ} (e : H.S.card ≤ 2^l) :
    Nat.card (groupOf L) ≤ 2^(l*(l+1)) := by
  haveI : Nonempty ↥H.S := H.present.to_subtype
  have t := Nat.card_congr (MonoidHom.ofInjective (b.faithful h)).toEquiv
  exact t.trans_le ((P.restrict H.closed).size_of_subgroup
    ((Fintype.card_coe H.S).trans_le e) _ (fun _ i => b.automorphisms h i))

theorem size {l : ℕ} (e : H.S.card ≤ 2^l) : L.length ≤ l*(l+1) := by
  have i := b.data.short (r,L) h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (i.trans (b.mass h e))

theorem length : L.length ≤ (H.S.card.log2+1)*(H.S.card.log2+2) :=
  b.size h Nat.lt_log2_self.le

end Sheet

end QIso.Follow

