import Supplement.Trace.Stream

/-!
# Adding charges to prefix readers

A run returns a suffix or a refusal, together with a nonnegative count.
A bound applies to arbitrary input. On a successful read the recorded
count is exact. A refusal never invokes the remaining readers.
-/
set_option autoImplicit false
namespace QIso.Supplement.Verification
open Trace
universe u

abbrev Meter := Bits → Option Bits × ℕ

structure Tracks (m : Meter) (r : Reader) (b : ℕ) : Prop where
  erase : ∀ s, (m s).1 = r s
  upper : ∀ s, (m s).2 ≤ b
  exact_read : ∀ s t, r s = some t → (m s).2 = b

def pay (p : ℕ) (m : Meter) : Meter := fun s =>
  let t := m s
  (t.1,p+t.2)

def halt : Meter := fun _ => (none,0)
def pass : Meter := fun s => (some s,0)

def compose (m n : Meter) : Meter := fun s =>
  let t := m s
  match t.1 with
  | none => (none,t.2)
  | some u => pay t.2 n u

variable {m n : Meter} {r q : Reader} {a b : ℕ}

theorem tracks_halt : Tracks halt (fun _ => none) 0 :=
  ⟨fun _ => rfl, fun _ => le_rfl, fun _ _ _ => rfl⟩

theorem tracks_pass : Tracks pass some 0 :=
  ⟨fun _ => rfl, fun _ => le_rfl, fun _ _ _ => rfl⟩

theorem Tracks.pay (p : ℕ) (t : Tracks m r a) : Tracks (pay p m) r (p+a) :=
  ⟨t.erase,fun s => Nat.add_le_add_left (t.upper s) _,
    fun s u e => congrArg (p+·) (t.exact_read s u e)⟩

theorem Tracks.compose (x : Tracks m r a) (y : Tracks n q b) :
    Tracks (compose m n) (chain r q) (a+b) := by
  constructor
  · intro s
    simp only [Verification.compose,x.erase,chain]
    cases r s with
    | none => rfl
    | some t => exact y.erase t
  · intro s
    simp only [Verification.compose]
    cases (m s).1 with
    | none => exact (x.upper s).trans (Nat.le_add_right _ _)
    | some t => exact Nat.add_le_add (x.upper s) (y.upper t)
  intro s u e
  obtain ⟨t,h,i⟩ := Option.bind_eq_some_iff.mp e
  simp only [Verification.compose,x.erase,h,Verification.pay,x.exact_read s t h,y.exact_read t u i]

variable {I : Type u}

def many (f : I → Meter) : List I → Meter
  | [] => pass
  | i::l => compose (f i) (many f l)

theorem tracks_many {f : I → Meter} {g : I → Reader} {w : I → ℕ}
    (h : ∀ i, Tracks (f i) (g i) (w i)) (l : List I) :
    Tracks (many f l) (sequence g l) (l.map w).sum := by
  induction l with
  | nil => exact tracks_pass
  | cons i l ih =>
    rw [many,sequence,List.map_cons,List.sum_cons]
    exact (h i).compose ih

/-- A mismatch, including an unexpected end, costs a single test. -/
def scan : Bits → Meter
  | [] => pass
  | a::l => fun s => match s with
    | [] => (none,1)
    | b::s => if a = b then pay 1 (scan l) s else (none,1)

theorem tracks_scan (p : Bits) : Tracks (scan p) (token p) p.length := by
  induction p with
  | nil => exact tracks_pass
  | cons a l ih =>
    constructor
    · intro s
      cases s with
      | nil => rfl
      | cons b s =>
        by_cases eq : a = b <;> simp [scan,token,pay,eq,ih.erase]
    · intro s
      have w : 1 ≤ (a::l).length := Nat.succ_pos _
      cases s with
      | nil => exact w
      | cons b s =>
        by_cases eq : a = b
        · simp only [scan,if_pos eq,List.length_cons,Nat.add_comm l.length 1]
          exact (ih.pay 1).upper s
        simp only [scan,if_neg eq]
        exact w
    intro s t h
    cases s with
    | nil => contradiction
    | cons b s =>
      by_cases eq : a = b
      · simp only [scan,if_pos eq,List.length_cons,Nat.add_comm l.length 1]
        rw [token,if_pos eq] at h
        exact (ih.pay 1).exact_read s t h
      simp [token,eq] at h

end QIso.Supplement.Verification
