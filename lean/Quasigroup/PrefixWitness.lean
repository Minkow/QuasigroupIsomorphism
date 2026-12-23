import Quasigroup.PrefixCount

/-! Reading a witness backwards. The preassigned prefix itself may
be dependent. The rule is imposed only at its actual arity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Prefix
open Finset
universe v
variable {A : Type v} [Fintype A] [DecidableEq A] {C u l k : ℕ}
    {f : List A → Prop} {p : List A} {R : Rank A} {S : Finset A}

def Captures (C u l : ℕ) (R : Rank A) (S : Finset A) (f : List A → Prop) : Prop :=
  ∀ (p : List A) (i : ℕ), p.length + i + 1 = l →
    ¬ live C u f (i+1) p → ∀ x, live C u f i (x :: p) → R.Has (p.toFinset ∪ S) x

theorem backwards {L : List A} (rule : Captures C u l R S f)
    (length : p.length + L.length = l) (h : f (L ++ p))
    (fresh : R.Adds (p.toFinset ∪ S) L) :
    live C u f L.length p := by
  induction L using List.reverseRecOn generalizing p with
  | nil => exact h
  | append_singleton L a ih =>
    have hi : R.Adds ((a::p).toFinset ∪ S) L := by
      have t := (Rank.adds_append.mp fresh).2
      simpa [insert_union] using t
    have last : ¬ R.Has (p.toFinset ∪ S) a := Rank.adds_one.mp fresh.tail
    rw [List.append_assoc,List.singleton_append] at h
    have e : p.length + L.length + 1 = l := by simpa [add_assoc] using length
    have z := ih (p := a::p) (by simp; omega) h hi
    rw [List.length_append,List.length_singleton]
    exact by_contra fun small => last (rule p L.length e small a z)

theorem witnesses {L : List A} (rule : Captures C u l R S f)
    (length : p.length + L.length = l) (h : f (L ++ p))
    (fresh : R.Adds (p.toFinset ∪ S) L) :
    Fintype.card A^L.length ≤ C^(price (u+p.length) L.length) * count f p L.length :=
  density (backwards rule length h fresh)

end QIso.Geometry.Prefix
