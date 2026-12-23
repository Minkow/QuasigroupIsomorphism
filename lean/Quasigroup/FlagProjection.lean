import Quasigroup.BlockFlag

/-! A lift above a labeled diagonal element on the whole flag
induces a lift with the same label on the tail. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.FlagLift
open Gluing Gluing.Patch Tensor BlockTest
universe u v w t d i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

variable {n : ℕ} {A : Fin (n+1) → Type t} [∀ j, AddCommGroup (A j)]
    [∀ j, DistribMulAction G (A j)]

def System.covers {m : ℕ} {D : Fin m → Type*} [∀ j, AddCommGroup (D j)]
    [∀ j, DistribMulAction G (D j)] (S : System G (∀ j, D j)) :=
  ∀ g, ∃ f, S.has g f ∧ Upper g f

theorem System.tail_covers (S : System G (∀ j, A j)) (h : S.covers) :
    (S.tail (pack A)).covers := by
  intro g
  obtain ⟨f,hf,T⟩ := h g
  let t : (∀ j : Fin n, A j.succ) →+ (∀ i, A i) :=
    f.comp ((pack A).toAddMonoidHom.comp (AddMonoidHom.inr _ _))
  let k : AddMonoid.End (∀ j : Fin n, A j.succ) :=
    AddMonoidHom.mk' (fun b i => t b i.succ) (by intro b c; dsimp only; rw [map_add]; rfl)
  let u : (∀ j : Fin n, A j.succ) →+ A 0 := (Pi.evalAddMonoidHom A 0).comp t
  refine ⟨k,⟨f,hf,u,?_⟩,?_⟩
  · intro a b
    have x : pack A (a,b) = pack A (a,0) + pack A (0,b) := by
      rw [←map_add,Prod.mk_add_mk,add_zero,zero_add]
    have y : (g • a + u b,k b) = (g • a,0)+(u b,k b) := by rw [Prod.mk_add_mk,zero_add]
    rw [x,map_add,T.on_first,y,map_add]
    exact congrArg (pack A (g • a,0) + ·) (Fin.cons_self_tail (t b)).symm
  intro i b lower
  change f (pack A (0,b)) i.succ = g • b i
  have z (j : Fin (n+1)) (l : i.succ < j) : pack A (0,b) j = 0 := by
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) l).elim
    | succ j => rw [at_tail,lower _ (Fin.succ_lt_succ_iff.mp l)]
  rw [T i.succ _ z,at_tail]

end QIso.FlagLift
