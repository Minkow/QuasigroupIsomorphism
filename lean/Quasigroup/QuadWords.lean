import Quasigroup.QuadSparse

/-! Convert a short-support witness to a list of cyclic coefficients. Only its value table is needed to find an exceptional linear functional. -/
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
namespace QIso.Fourier
open Finset Shifts
universe u v w t
variable {G : Type u} [AddCommGroup G] [Fintype G]
  {H : Type v} [AddCommGroup H] [Fintype H]
  {n : ℕ} [NeZero n]
namespace Predictor
variable {Γ : Set (Pair n G)} {k : ℕ}

def letter (v : Option (Γ × ZMod n)) (x : G) : ZMod n :=
  match v with
  | none => 0
  | some (a,c) => c*a.val.1 x

def word (a : Fin k → Option (Γ × ZMod n)) (x : G) := ∑ i, letter (a i) x

def combine (a : Fin k → Option Γ) (c : Fin k → ZMod n) (x : G) :=
  ∑ i, c i * (entry Γ (a i)).1 x

omit [Fintype G] [NeZero n] in
theorem words (a : Fin k → Option Γ) (c : Fin k → ZMod n) :
    ∃ u : Fin k → Option (Γ × ZMod n), word u = combine a c := by
  refine ⟨fun i => (a i).map (fun x => (x,c i)),?_⟩
  funext x
  exact sum_congr rfl fun i _ => by cases e : a i <;> simp [e,entry,letter]

omit [Fintype G] [NeZero n] in
theorem represent_word (a : Fin k → Option Γ) {v : Pair n G} (i : v ∈ span a) :
    ∃ u : Fin k → Option (Γ × ZMod n), word u = v.1 := by
  have h : ∃ c, combine a c = v.1 := by
    induction i using AddSubgroup.closure_induction with
    | mem w p =>
      obtain ⟨j,rfl⟩ := p
      refine ⟨fun t => if t = j then 1 else 0,?_⟩
      funext x
      simp [combine,ite_mul]
    | zero => exact ⟨0,by funext x; simp [combine]⟩
    | add x y _ _ l r =>
      obtain ⟨c,f⟩ := l
      obtain ⟨d,g⟩ := r
      refine ⟨c+d,?_⟩
      rw [Prod.fst_add,← f,← g]
      funext t
      simp only [combine,Pi.add_apply,add_mul,sum_add_distrib]
    | neg x _ h =>
      obtain ⟨c,f⟩ := h
      refine ⟨-c,?_⟩
      rw [Prod.fst_neg,← f]
      funext t
      simp only [combine,Pi.neg_apply,neg_mul,sum_neg_distrib]
  obtain ⟨c,rfl'⟩ := h
  obtain ⟨u,t⟩ := words a c
  exact ⟨u,t.trans rfl'⟩

theorem count_words (Γ : Set (Pair n G)) (k : ℕ) :
    Fintype.card (Fin k → Option (Γ × ZMod n)) = (1+n*Fintype.card Γ)^k := by
  simp only [Fintype.card_fun,Fintype.card_option,Fintype.card_prod,ZMod.card,Fintype.card_fin]
  rw [mul_comm,add_comm]

end Predictor

end QIso.Fourier

