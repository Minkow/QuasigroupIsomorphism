import Quasigroup.ClusterCompute

/-! Fixed-length words in the supplied order. This order is used only to select a source witness. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t

variable {Z : Type u} {l : List Z} {n : ℕ}

def words (l : List Z) : (n : ℕ) → List (Fin n → Z)
  | 0 => [Fin.elim0]
  | n+1 =>
    let tail := words l n
    l.flatMap fun a => tail.map (fun v => Fin.cons a v)

theorem all_words (h : ∀ a, a ∈ l) (u : Fin n → Z) : u ∈ words l n := by
  induction n with
  | zero =>
    rw [words,List.mem_singleton]
    exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [words]
    exact List.mem_flatMap.mpr ⟨u 0,h _,List.mem_map.mpr
      ⟨Fin.tail u,ih _,Fin.cons_self_tail u⟩⟩

theorem word_count (l : List Z) (n : ℕ) : (words l n).length = l.length^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,pow_succ']
    have c (s : List Z) :
        (s.flatMap (fun a => (words l n).map
          (fun v => (Fin.cons a v : Fin (n+1) → Z)))).length = s.length*l.length^n := by
      induction s with
      | nil => simp
      | cons a s t =>
        rw [List.flatMap_cons,List.length_append,List.length_map,t,ih,List.length_cons]
        ring
    exact c l

end QIso.Numbering

