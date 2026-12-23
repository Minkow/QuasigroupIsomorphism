import Mathlib.Data.List.FinRange

/-!
# Reading a prescribed prefix of a binary stream

A reader can refuse the stream. On success it returns the unconsumed
suffix. Concatenation therefore forces the verifier to read every child
in order, even when several children have the same description.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
universe u
abbrev Bits := List Bool
abbrev Reader := Bits → Option Bits

def Reads (r : Reader) (p : Bits) (ok : Prop) : Prop :=
  ∀ s t, r s = some t ↔ s = p ++ t ∧ ok

def token : Bits → Reader
  | [],s => some s
  | _::_,[] => none
  | a::l,b::s => if a = b then token l s else none

theorem token_reads (p : Bits) : Reads (token p) p True := by
  intro s t
  induction p generalizing s with
  | nil => simp [token]
  | cons a l ih =>
    cases s with
    | nil => simp [token]
    | cons b s =>
      by_cases eq : a = b
      · subst b
        simp [token,ih]
      simp [token,eq,Ne.symm eq]

def chain (a b : Reader) : Reader := fun s => (a s).bind b

theorem Reads.chain {a b : Reader} {x y : Bits} {P Q : Prop}
    (ha : Reads a x P) (hb : Reads b y Q) :
    Reads (chain a b) (x ++ y) (P ∧ Q) := by
  intro s t
  rw [Trace.chain,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p,u,v⟩
    obtain ⟨e,h⟩ := (ha _ _).mp u
    obtain ⟨r,k⟩ := (hb _ _).mp v
    exact ⟨by rw [e,r,List.append_assoc],h,k⟩
  rintro ⟨rfl,h,k⟩
  exact ⟨y ++ t,(ha _ _).mpr ⟨List.append_assoc _ _ _,h⟩,(hb _ _).mpr ⟨rfl,k⟩⟩

theorem Reads.iff {a : Reader} {x : Bits} {P Q : Prop} (h : Reads a x P) (e : P ↔ Q) :
    Reads a x Q :=
  fun s t => (h s t).trans (and_congr Iff.rfl e)

theorem Reads.prefix {a : Reader} {x : Bits} {P : Prop} (h : Reads a x P) (b : Bits) :
    Reads (Trace.chain (token b) a) (b ++ x) P :=
  ((token_reads b).chain h).iff (by simp)

variable {I : Type u}

def sequence (f : I → Reader) : List I → Reader
  | [] => some
  | i::l => chain (f i) (sequence f l)

theorem sequence_reads {f : I → Reader} {g : I → Bits} {P : I → Prop}
    (h : ∀ i, Reads (f i) (g i) (P i)) (l : List I) :
    Reads (sequence f l) (l.flatMap g) (∀ i ∈ l, P i) := by
  induction l with
  | nil => intro s t; simp [sequence]
  | cons i l ih =>
    rw [sequence,List.flatMap_cons]
    exact ((h i).chain ih).iff (by simp)

def verify (r : Reader) (s : Bits) : Bool :=
  match r s with
  | some [] => true
  | _ => false

theorem Reads.verify {r : Reader} {p : Bits} {P : Prop} (h : Reads r p P) (s : Bits) :
    verify r s = true ↔ s = p ∧ P := by
  have t : Trace.verify r s = true ↔ r s = some [] := by
    unfold Trace.verify
    cases r s with
    | none => simp
    | some l => cases l <;> simp
  simpa using t.trans (h s [])

end QIso.Supplement.Trace
