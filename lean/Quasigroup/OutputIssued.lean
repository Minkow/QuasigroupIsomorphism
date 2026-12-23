import Quasigroup.OutputCertify

/-! Both outcomes of certificate generation are meaningful. A returned proof passes the standalone checker. For valid input, absence of a generated proof means an equivalence exists. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)
open Input Short
variable (P Q : Table (Fin n))
open Refute
variable (k : Task) {D E : Grid} {v : Bundle}

theorem issued (u : issue k D E = .ok (some v)) :
    verify k D E v = .ok true := by
  obtain ⟨h,R,S,p,q,e⟩ := validated (issueOp k) u
  letI : NeZero D.size := h
  simp only [issueOp] at e
  split at e
  next b =>
    obtain rfl := Option.some.inj e
    have a := evaluate R S (checkOp k (certificate R S k))
    rw [p,q] at a
    exact a.trans (congrArg Except.ok b)
  contradiction

theorem no_certificate (u : issue k D E = .ok none) :
    ∃ r, solve k D E = .ok r ∧ r.data.isSome = true := by
  obtain ⟨h,R,S,p,q,e⟩ := validated (issueOp k) u
  letI : NeZero D.size := h
  have t := roundtrip R S k
  rw [p,q] at t
  refine ⟨_,t,?_⟩
  cases b : (run R S k).data with
  | some => rfl
  | none =>
    obtain ⟨x,i,_⟩ := verify_complete k t b
    rw [u] at i
    cases i

end QIso.Output

