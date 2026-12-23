import Quasigroup.CarryNamed
import Quasigroup.CarryExtend

/-! The kernel fixing the old points has a faithful family of restrictions with one new root each. Its nonabelian simple sections have order at most the table order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}
variable {o : Sheet H K} {v : Sheet H' K'} {f g : Perm α}
namespace Hit
variable (a : Hit o) (d : Hit v) (le : v.data.read.accepts ⊆ o.data.read.accepts)

omit [Fintype α] in
theorem prev_fixed (p : (a.prev d le).ker) (x : α) (i : x ∈ H.S) : p.val.val x = x := by
  rw [← a.prev_eq d le _ _ i,MonoidHom.mem_ker.mp p.property]
  rfl

def pieces (w : Named H v) :
    Blocks ↥w.list (d.group.subtype.comp (a.prev d le).ker.subtype) 1 where
  part := w.set
  stable p := w.stable d p.val.property
  roots i := by
    obtain ⟨x,m,u⟩ := w.one i
    refine ⟨{x},(card_singleton _).le,fun p q eq y h => ?_⟩
    refine d.generates p.val.property q.val.property
      (Set.union_subset (show (↑H.S : Set α) ⊆ ↑H'.S from w.old)
        (Set.singleton_subset_iff.mpr (w.sub i m))) ?_ (u h)
    rintro z (t|rfl)
    · exact (a.prev_fixed d le p _ t).trans (a.prev_fixed d le q _ t).symm
    exact eq (mem_singleton_self _)
  full p h := Subtype.ext (Subtype.ext (w.spans d p.val.property (a.prev_fixed d le p) h))

theorem named_bound (w : Named H v) (ambient : Fintype.card α ≤ n) (positive : 0 < k) :
    Cap (a.prev d le).ker ((k:ℝ)*Real.logb 2 n) := by
  haveI : Nonempty α := ⟨H.present.choose⟩
  intro U T _ _ _ s j h q e
  have i : (1:ℝ) ≤ k := by exact_mod_cast positive
  have l : (1:ℝ) ≤ n := by exact_mod_cast Fintype.card_pos.trans_le ambient
  exact ((a.pieces d le w).ambient ambient U T s j h q e).trans
    (mul_le_mul_of_nonneg_right (by simpa using i) (Real.logb_nonneg (by norm_num) l))

end Hit

end QIso.Carry

