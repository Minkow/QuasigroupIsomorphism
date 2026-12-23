import Quasigroup.FinestMove

/-! The stabilizer of a block acts via its own column map. The kernel of the block permutation acts on all columns. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {I : Type v} [Fintype I]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]
  {U : Type v} [AddCommGroup U] [Module (ZMod p) U] [Nontrivial U]
  (b : V ≃ₗ[ZMod p] (I → U)) (perm : Permutes b (⊤ : Subgroup G))

def stay (i : I) : Subgroup G where
  carrier := {g | action b perm g i = i}
  one_mem' := by rw [Set.mem_setOf_eq,map_one,Equiv.Perm.one_apply]
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    rw [map_mul,Equiv.Perm.mul_apply,hy,hx]
  inv_mem' := by
    intro x hx
    apply (action b perm x).injective
    rw [←Equiv.Perm.mul_apply,←map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply]
    exact Eq.symm hx

theorem fixed (i : I) (g : stay b perm i) : action b perm g.val i = i := g.property

theorem inside (i : I) : (action b perm).ker ≤ stay b perm i :=
  fun _ h => by change action b perm _ i = i; rw [MonoidHom.mem_ker.mp h,Equiv.Perm.one_apply]

def localAction (i : I) : DistribMulAction (stay b perm i) U where
  smul g := move b perm g.val i
  one_smul := identity b perm i
  mul_smul g h x := by
    change move b perm (g.val*h.val) i x = move b perm g.val i (move b perm h.val i x)
    rw [move_product,fixed]
  smul_zero g := map_zero (move b perm g.val i)
  smul_add g := map_add (move b perm g.val i)

theorem local_eq (i : I) (g : stay b perm i) (x : V) :
    letI := localAction b perm i
    g • b x i = b (g.val • x) i := by
  change move b perm g.val i (b x i) = _
  rw [move_eq,fixed]

end QIso.Finest

