import Quasigroup.LatinInput
import Quasigroup.CacheExpense

/-! A polynomial bound for all calls to the sifting routine in the final incremental compression, including table maintenance. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) (C : Provider (Fin n))

open Sims.Cache

def sifts :=
  match m.raw (standard n) P Q a C with
  | none => 0
  | some (_,L) => tests (List.finRange (3*n)) (3*n) (encode (tagged n)).toMonoidHom L

def ceiling (n : ℕ) :=
  let t := (3*n)*(3*n)
  m.calls n * (childLimit n+1) + (t+finalLimit n)*width t (finalLimit n)

theorem compression (u : ShortOutput C) : m.sifts P Q a C ≤ m.ceiling n := by
  rw [sifts]
  cases e : m.raw (standard n) P Q a C with
  | none => exact Nat.zero_le _
  | some y =>
    obtain ⟨r,L⟩ := y
    let x := build (List.finRange (3*n)) (3*n) (encode (tagged n)).toMonoidHom L
    have v : m.solve P Q a C = some (r,x.1) := by
      rw [solve,e]
      rfl
    have l : x.1.length ≤ finalLimit n := ((m.correct P Q a C).2.1 _ _ v).2.2.2
    have t := Sims.Cache.bound (Nat.card_fin _).le Sims.Packed.base L l
    rw [List.length_finRange] at t
    exact le_trans t (Nat.add_le_add_right ((Nat.le_succ _).trans (m.input P Q a C u e)) _)

end Mode

end QIso.Latin

