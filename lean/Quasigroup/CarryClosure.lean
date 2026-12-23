import Quasigroup.CarryForget

/-! Equality on a small set of roots propagates through ambient products as long as the roots belong to the current table. -/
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
variable (a : Hit o)

omit [Fintype α]

theorem closed (u : f ∈ a.group) (v : g ∈ a.group) :
    P.Closed {x | x ∈ H.S ∧ f x = g x} := by
  intro x y h t
  refine ⟨H.closed h.1 t.1,?_⟩
  rw [a.product u x h.1 y t.1,a.product v x h.1 y t.1,h.2,t.2]

theorem generates (u : f ∈ a.group) (v : g ∈ a.group) {X : Set α}
    (inside : X ⊆ ↑H.S) (eq : Set.EqOn f g X) : Set.EqOn f g (P.gen X) :=
  fun _ i => (P.gen_le (a.closed u v) (fun _ h => ⟨inside h,eq h⟩) i).2

theorem enough (u : f ∈ a.group) {X : Set α} (inside : X ⊆ ↑H.S)
    (fills : (↑H.S : Set α) ⊆ P.gen X) (fixed : ∀ x ∈ X, f x = x) : f = 1 :=
  a.unique u a.group.one_mem (fun _ h => a.generates u a.group.one_mem inside
    (fun x hx => fixed x hx) (fills h))

theorem of_seed {x y : α} (e : (↑H.S : Set α) = P.gen {x})
    (t : ∀ f ∈ o.data.read.accepts, f x = y)
    (p : a.group) : p = 1 := by
  have i : ({x} : Set α) ⊆ ↑H.S := e.symm ▸ P.seed _
  refine Subtype.ext (a.enough p.property i e.subset ?_)
  rintro _ rfl
  exact a.r.injective ((t _ (a.allows p.property)).trans (t _ a.base).symm)

end Hit

end QIso.Carry

