import Quasigroup.OutputNegative

/-! Validity and completeness of the integer certificates at the array boundary. An unsuccessful verification of a user-supplied certificate does not certify equivalence. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)
open Input Short
variable (P Q : Table (Fin n))
open Refute
variable (k : Task)

def checkOp (k : Task) (v : Bundle) : Routine Bool :=
  fun {_} _ R S => accepts R S k v

def issueOp (k : Task) : Routine (Option Bundle) :=
  fun {_} _ R S =>
    let t := certificate R S k
    if accepts R S k t then some t else none

def issue (k : Task) (D E : Grid) := applyTo (issueOp k) D E
def verify (k : Task) (D E : Grid) (v : Bundle) := applyTo (checkOp k v) D E

variable {D E : Grid} {v : Bundle}

theorem verify_sound (e : verify k D E v = .ok true) :
    ∃ r, solve k D E = .ok r ∧ r.data = none ∧ r.calls = v.length := by
  obtain ⟨h,R,S,p,q,o⟩ := validated (checkOp k v) e
  letI : NeZero D.size := h
  obtain ⟨a,b⟩ := refuted R S k (v := v) o
  have u := roundtrip R S k
  rw [p,q] at u
  exact ⟨_,u,a,b.symm⟩

theorem verify_complete {r : Result} (e : solve k D E = .ok r) (a : r.data = none) :
    ∃ t, issue k D E = .ok (some t) ∧ verify k D E t = .ok true ∧
      amount t ≤ r.calls*((D.size+1)*D.size^(D.size.log2+1)) ∧
      ∀ w ∈ t, ∀ i ∈ w, i < 2^((D.size.log2+1)*2) := by
  obtain ⟨h,R,S,p,q,rfl⟩ := accepted e
  letI : NeZero D.size := h
  let t := certificate R S k
  have b := (certified R S k).mpr a
  have u := evaluate R S (issueOp k)
  have l := evaluate R S (checkOp k t)
  rw [p,q] at u l
  refine ⟨t,?_,?_,size R S k⟩
  · rw [issue,u]
    simp only [issueOp,if_pos b,t]
  rw [verify,l]
  exact congrArg Except.ok b

theorem existence : (∃ t, verify k D E t = .ok true) ↔
    ∃ r, solve k D E = .ok r ∧ r.data = none := by
  constructor
  · rintro ⟨_,e⟩
    obtain ⟨r,u,b,_⟩ := verify_sound k e
    exact ⟨r,u,b⟩
  rintro ⟨r,e,a⟩
  obtain ⟨t,_,u,_⟩ := verify_complete k e a
  exact ⟨t,u⟩

end QIso.Output

