import Quasigroup.SweepQuotient

/-! The simultaneous descent still obeys the ternary law. The middle representatives need only agree after quotienting, so an adjustment within their common fiber is essential. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
variable {α : Type t} {p : X → α} {q : Y → α} {e : X ≃ Y}
namespace Motion
variable (F : Motion s X Y) (p : X → α) (q : Y → α)

variable (equal : ∀ g h, Compatible p q (F.act g h))

def collapse : Motion s (Set.range p) (Set.range q) where
  act g h := (equal g h).descend
  triple := by
    intro a b c d u v w t i x y h
    obtain ⟨x,rfl⟩ := tag_all p x
    let z := (F.act b v).symm (F.act c w x)
    have hz := (F.act b v).apply_symm_apply (F.act c w x)
    have eq : y = tag p z := by
      apply (equal b v).descend.injective
      rw [← h,Compatible.eval,Compatible.eval,hz]
    rw [eq,Compatible.eval,Compatible.eval,F.triple u v w t i x z hz.symm]

def matchPair (p : X → α) (q : Y → α) (x : X × X) (y : Y × Y) :=
  p x.1 = p x.2 ↔ q y.1 = q y.2

theorem square_pair : Square (matchPair p q) :=
  fun _ _ _ _ a b c => a.trans (b.symm.trans c)

variable [Fintype X] (member : G → List G → Bool)
  (ok : ∀ g A, member g A = true ↔ g ∈ groupOf A)

def reduce := F.pairs.test member (matchPair p q)

include ok
theorem reduce_iff (g : G) :
    Has (F.reduce p q member) g ↔ ∃ h : Has s g, Compatible p q (F.act g h) := by
  rw [reduce,test_correct member _ ok (square_pair p q)]
  exact exists_congr fun h => ⟨fun t x y => t (x,y), fun t x => t x.1 x.2⟩

theorem keeps (g : G) (h : Has (F.reduce p q member) g) : Has s g :=
  ((F.reduce_iff p q member ok g).mp h).choose

theorem passed (g : G) (h : Has (F.reduce p q member) g) :
    Compatible p q (F.act g (F.keeps p q member ok g h)) :=
  ((F.reduce_iff p q member ok g).mp h).choose_spec

def update : Motion (F.reduce p q member) (Set.range p) (Set.range q) :=
  (F.below (F.keeps p q member ok)).collapse p q (F.passed p q member ok)

end Motion

end QIso.Sweep

