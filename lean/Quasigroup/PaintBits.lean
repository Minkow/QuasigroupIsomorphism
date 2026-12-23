import Quasigroup.ParallelGraph

/-! Test the mark by eight Boolean lookups and one equality, even
when rows repeat. No search over lifts of the signed tuple is needed. -/
set_option autoImplicit false
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    (φ : ∀ k, R →+ B k)


namespace Pattern
variable (b : Pattern I R Z)

def active (e : Eight I) : Bool :=
  let t := fun i => (b.label i).isSome
  t e.1.1.1 && (t e.1.1.2 && (t e.1.2.1 && (t e.1.2.2 &&
    (t e.2.1.1 && (t e.2.1.2 && (t e.2.2.1 && t e.2.2.2))))))

omit [AddCommGroup R] in
theorem active_iff (e : Eight I) :
    b.active e = true ↔ ∃ v : Eight b.Open, across Subtype.val v = e := by
  simp only [active,Bool.and_eq_true]
  constructor
  · rintro ⟨a,h,c,d,r,s,t,u⟩
    exact ⟨(((⟨_,a⟩,⟨_,h⟩),(⟨_,c⟩,⟨_,d⟩)),((⟨_,r⟩,⟨_,s⟩),(⟨_,t⟩,⟨_,u⟩))),rfl⟩
  rintro ⟨⟨⟨⟨a,h⟩,c,d⟩,⟨r,s⟩,t,u⟩,rfl⟩
  exact ⟨a.property,h.property,c.property,d.property,r.property,s.property,t.property,u.property⟩

def bit [DecidableEq R] (e : Eight I) (y : R) :=
  b.active e && decide (y = delta b.time e)

end Pattern

namespace Action
variable (P : Action G I A R) (b c : Pattern I R Z)

theorem mark_bit [DecidableEq R] (e : P.Axis) :
    b.bit e.1.val e.2 = true ↔ P.Mark b e := by
  rw [Pattern.bit,Bool.and_eq_true,Pattern.active_iff,decide_eq_true_iff]
  rfl

variable [∀ k, DecidableEq (B k)]

def bits : P.Points φ → Option Z ⊕ Bool
  | .inl i => .inl (b.label i)
  | .inr ⟨k,a⟩ => .inr ((b.reduce (φ k)).bit a.1.val a.2)

theorem paint_bits (x y : P.Points φ) :
    P.bits φ b x = P.bits φ c y ↔ P.paint φ b x = P.paint φ c y := by
  rcases x with i|⟨k,v⟩ <;> rcases y with j|⟨r,w⟩
  · simp [bits,paint]
  · simp [bits,paint]
  · simp [bits,paint]
  rw [bits,bits,paint,paint,Sum.inr.injEq,Sum.inr.injEq,Bool.eq_iff_iff,mark_bit,mark_bit]
  exact ⟨propext,Iff.of_eq⟩

end Action
end QIso.Shifts
