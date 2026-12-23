import Quasigroup.WindowRunAgreement

/-! Transport the objective and the greatest minimizer across a local relabelling. Every competitor may be transported back with its own representatives. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
variable [AddCommGroup G] {W : Window G} {C : Finset G}
variable {U : Window G} {V : Type u} [AddCommGroup V] {X : Ω → G}
namespace Agreement
variable (a : Agreement W U r) (S : W.Space V r)
include a

variable (pos : 0 < r) (hx : W.Fits X 1)
include hx pos

theorem blocks :
    W.blockOf X S.code = U.blockOf X (a.transfer S).code := by
  funext x
  ext y
  exact a.code_mem S ((W.sub _ _).trans ((Nat.add_le_add (hx x) (hx y)).trans (by omega)))

variable [Fintype Ω] [Nonempty Ω]

theorem price :
    W.price X S.code = U.price X (a.transfer S).code := by
  rw [Window.price,Window.price,a.blocks S pos hx,S.code_card,Space.code_card]

omit pos hx [Fintype Ω] [Nonempty Ω] in
theorem fits (hx : W.Fits X 1) : U.Fits X 1 :=
  fun x => by rw [a.size]; exact hx x

variable [Finite V]

theorem minimizes (h : W.Minimizes X r S.code) :
    U.Minimizes X r (a.transfer S).code := by
  refine ⟨(a.transfer S).feasible,?_⟩
  rintro _ ⟨V',g,f,D,rfl⟩
  rw [← a.price S pos hx,a.symm.price D pos (a.fits hx)]
  exact h.2 _ (a.symm.transfer D).feasible

theorem canonical (h : W.Canonical X r S.code) :
    U.Canonical X r (a.transfer S).code := by
  refine ⟨a.minimizes S pos hx h.1,?_⟩
  intro D m
  obtain ⟨V',g,f,T,rfl⟩ := m.1
  have less := h.2 _ (a.symm.minimizes T pos (a.fits hx) m)
  rintro _ ⟨i,rfl⟩
  apply (a.code_mem S (x := T.rep i) (by rw [← a.size]; exact (T.short _).trans (by omega))).mp
  exact less ⟨i,rfl⟩

end Agreement

end QIso.WindowRun

