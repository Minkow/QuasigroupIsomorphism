import Quasigroup.LatinPacked
import Quasigroup.JoinLength

/-! Measure the generator input to the final compression, including the cost of changing representatives between successful calls. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) (C : Provider (Fin n))

def childLimit (n : ℕ) := (n.log2+1)*(n.log2+2)
def finalLimit (n : ℕ) := 3+(n.log2+1)*(n.log2+3)
def calls (n : ℕ) := m.options*n^2

def ShortOutput (C : Provider (Fin n)) :=
  ∀ P Q r L, C.run P Q = some (r,L) → L.length ≤ childLimit n

theorem classic_short [NeZero n] : ShortOutput (classic n) := by
  intro P Q r L h
  exact ((Miller.specification P Q).2.1 r L h).2.2.2

theorem size : (m.menu (standard n)).length = m.calls n := by
  rw [m.length,Fintype.card_fin,calls]

theorem input (u : ShortOutput C) {r : Perm (Point (Fin n))} {L : List (Perm (Point (Fin n)))}
    (e : m.raw (standard n) P Q a C = some (r,L)) :
    L.length + 1 ≤ m.calls n * (childLimit n+1) := by
  have c : (m.children (standard n) P Q a C).length = m.calls n := by
    rw [children,List.length_map,size]
  rw [← c]
  apply Records.join_length _ _ e
  intro s t x h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp t
  have l := projected_size (standard n) P Q a C i
  rw [h] at l
  cases j : issued (standard n) P Q a C i with
  | none => rw [j] at l; contradiction
  | some y =>
    obtain ⟨g,S⟩ := y
    rw [j] at l
    exact le_trans (Option.some.inj l).le (u _ _ g S j)

end Mode

end QIso.Latin

