import Quasigroup.NumberWords

/-! Enumerate independent short offer lists. Length bounds count duplicates and include the unique empty tuple. -/
set_option autoImplicit false
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}

def choices {A : Type w} : (n : ℕ) → (Fin n → List A) → List (Fin n → A)
  | 0,_ => [Fin.elim0]
  | n+1,L =>
    let Y := choices n (fun i => L i.succ)
    (L 0).flatMap fun x => Y.map (fun y => Fin.cons x y)

theorem choice_mem (L : Fin n → List A) (x : Fin n → A) :
    x ∈ choices n L ↔ ∀ i, x i ∈ L i := by
  induction n with
  | zero =>
    exact iff_of_true (List.mem_singleton.mpr (funext fun i => Fin.elim0 i))
      (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [choices]
    constructor
    · intro m
      obtain ⟨z,t,d⟩ := List.mem_flatMap.mp m
      obtain ⟨w,b,rfl⟩ := List.mem_map.mp d
      intro i
      cases i using Fin.cases with
      | zero => exact t
      | succ i => exact (ih _ _).mp b i
    intro h
    exact List.mem_flatMap.mpr ⟨x 0,h _,List.mem_map.mpr
      ⟨Fin.tail x,(ih _ _).mpr (fun i => h _),Fin.cons_self_tail x⟩⟩

theorem choices_step (L : Fin (n+1) → List A) :
    (choices (n+1) L).length = (L 0).length * (choices n (fun i => L i.succ)).length := by
  rw [choices]
  generalize choices n _ = Y
  generalize L 0 = S
  induction S with
  | nil => simp
  | cons x S ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons]
    rw [Nat.add_mul,one_mul,add_comm]

theorem choices_length (L : Fin n → List A) (h : ∀ i, (L i).length ≤ k) :
    (choices n L).length ≤ k^n := by
  induction n with
  | zero => simp [choices]
  | succ n ih =>
    rw [choices_step,pow_succ']
    exact Nat.mul_le_mul (h 0) (ih _ (fun i => h i.succ))

end QIso.Catalog

