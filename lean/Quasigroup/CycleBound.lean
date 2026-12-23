import Quasigroup.FreeCentral

/-! The degree bounds every cyclic subgroup acting freely off zero,
and hence every abelian subgroup with that property. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

variable (p : Powers ρ N) (h : FreeOn ρ H)

include h in
theorem FreeOn.word_ne (g : H) (L : List ℕ) (nz : ∀ i ∈ L, g^(i+1) ≠ 1)
    {x : M} (ne : x ≠ 0) :
    word ρ (fun k : ℕ => g.val^(k+1)) L x ≠ 0 := by
  induction L with
  | nil => exact ne
  | cons i L ih =>
    have f := ih (fun j m => nz j (.tail _ m))
    rw [word_cons,AddMonoid.End.coe_mul,Function.comp_apply]
    intro eq
    have t : g.val^(i+1) ≠ 1 := fun e =>
      nz i (.head _) (Subtype.ext ((Subgroup.coe_pow _ _ _).trans e))
    exact f (h _ (H.pow_mem g.property _) t _ (sub_eq_zero.mp eq))

include p h
variable [Nontrivial M]

theorem FreeOn.order (g : H) : orderOf g ≤ N := by
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  by_contra! bad
  have nz (i : ℕ) (m : i ∈ List.range N) : g^(i+1) ≠ 1 := by
    intro e
    have d := Nat.le_of_dvd (Nat.succ_pos i) (orderOf_dvd_of_pow_eq_one e)
    exact bad.not_ge (d.trans (List.mem_range.mp m))
  exact h.word_ne g _ nz hx (DFunLike.congr_fun (p g.val) x)

theorem FreeOn.size [Finite M] [Finite G] (ab : ∀ x y : H, x*y = y*x) :
    Nat.card H ≤ N := by
  obtain ⟨g,e⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (h.cyclic ab)
  exact e ▸ h.order p g

end QIso.Soluble.Linear
