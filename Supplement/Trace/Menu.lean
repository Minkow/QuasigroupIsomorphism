import Supplement.Trace.Stream
import Quasigroup.LatinMenu

/-!
# Complete rejection across a Latin square menu

The verifier gets the permitted permutations and origins from the
problem, independently of the stream. A predicate on the lifted
permutation accommodates both plain and colored comparisons.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
open Equiv Miller Latin
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode)
  (C : Perm (Point (Fin n)) → Prop)

def Denied (e : Entry (Fin n)) : Prop :=
  let d := standard n
  let R := rotate d Q e.1
  ¬ ∃ s, (normalized d P a).Iso (normalized d R e.2) s ∧
    C (act e.1 (extend d P R a e.2 s))

theorem menu_iff :
    (∀ e ∈ m.menu (standard n), Denied P Q a C e) ↔
      ¬ ∃ g, m.Rel P Q g ∧ C g := by
  let d := standard n
  constructor
  · rintro h ⟨_,⟨σ,u,p,v,rfl⟩,col⟩
    obtain ⟨i,j⟩ := recover d P (rotate d Q σ) a p ((parastrophe d P Q σ p).mp v)
    let e : Entry (Fin n) := (σ,land a p)
    exact h e ((m.mem_menu d e).mpr u) ⟨p 2,i,(congrArg (C ∘ act σ) j).mpr col⟩
  rintro h e t ⟨s,i,col⟩
  have u := (extends_iso d P (rotate d Q e.1) a e.2 s i).1
  exact h ⟨_,⟨e.1,(m.mem_menu d e).mp t,_,(parastrophe d P Q e.1 _).mpr u,rfl⟩,col⟩

theorem menu_reads {f : Entry (Fin n) → Reader} {p : Entry (Fin n) → Bits}
    (t : ∀ e, Reads (f e) (p e) (Denied P Q a C e)) :
    Reads (sequence f (m.menu (standard n))) ((m.menu (standard n)).flatMap p)
      (¬ ∃ g, m.Rel P Q g ∧ C g) :=
  (sequence_reads t _).iff (menu_iff P Q a m C)

end QIso.Supplement.Trace
