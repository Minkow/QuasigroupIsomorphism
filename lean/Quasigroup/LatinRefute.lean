import Quasigroup.LatinBuffered
import Quasigroup.RefuteBatch

/-! For either equivalence relation the exact obstruction is a refutation of every normalized table comparison. This equivalence uses no invocation of the group membership routine. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) (C : Provider (Fin n))

open Refute

def query (e : Entry (Fin n)) : Query n :=
  let d := standard n
  (normalized d P a, normalized d (rotate d Q e.1) e.2)

def queries : List (Query n) :=
  (m.menu (standard n)).map (query P Q a)

theorem query_count : (m.queries P Q a).length = m.calls n := by
  rw [queries,List.length_map,size]

theorem impossible : No (m.queries P Q a) ↔
    ¬∃ σ, m.accepts σ ∧ ∃ p, Valid P Q σ p := by
  let d := standard n
  constructor
  · rintro b ⟨σ,u,p,h⟩
    let T := rotate d Q σ
    have v := (parastrophe d P Q σ p).mp h
    let e := (σ,land a p)
    have t : query P Q a e ∈ m.queries P Q a :=
      List.mem_map_of_mem ((m.mem_menu d e).mpr u)
    exact b _ t ⟨p 2,(recover d P T a p v).1⟩
  rintro u q w ⟨s,h⟩
  obtain ⟨e,j,rfl⟩ := List.mem_map.mp w
  exact u ⟨e.1,(m.mem_menu d e).mp j,_,(parastrophe d P Q e.1 _).mpr
    (extends_iso d P (rotate d Q e.1) a e.2 s h).1⟩

theorem no_output [NeZero n] :
    No (m.queries P Q (0,0)) ↔ m.run P Q = none := by
  rw [impossible,(m.run_spec P Q).1]

end Mode

end QIso.Latin

