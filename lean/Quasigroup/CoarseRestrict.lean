import Quasigroup.CoarseAnswer
import Quasigroup.InsideList

/-! The equations in the restricted group are genuine equations
in compatible vectors. Pushing an answer back restores the outside
representative on the left. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable {P : Action G I A R}
variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    {φ : ∀ k, R →+ B k}

open Short Schreier Glue
variable {b c : Pattern I R Z} {u : G} {S : List G}

namespace CoarseAnswer
variable (h : P.CoarseAnswer φ b c u S)

include h

theorem source (k : K) (g : groupOf S) :
    (h.live.reduce (φ k)).error (φ k ∘ b.times) g ∈ compatible (h.live.reduce (φ k)).L :=
  (P.reduce (φ k)).error_ok (b.reduce (φ k)) (groupOf S) h.stable g
    (((h.right g).mp g.property).2 k)

theorem goal (k : K) :
    φ k ∘ P.target b c u - φ k ∘ b.times ∈ compatible (h.live.reduce (φ k)).L := by
  have e : (P.reduce (φ k)).target (b.reduce (φ k)) (c.reduce (φ k)) u =
      φ k ∘ P.target b c u := funext (target_reduce (P := P) (b := b) (c := c) (φ k) u)
  rw [←e]
  exact (P.reduce (φ k)).target_ok _ _ u (h.rep.2 k)

theorem exists_live (g : G) :
    P.Exact b c g ↔ ∃ x : groupOf S, h.live.move x b.times = P.target b c u ∧ x.val = u⁻¹*g := by
  constructor
  · intro ex
    have m : u⁻¹*g ∈ groupOf S := (h.valid g).mp (ex.coarse φ)
    refine ⟨⟨_,m⟩,(P.actual b c u (groupOf S) h.stable h.rep.1 _).mp ?_,rfl⟩
    change P.Exact b c (u*(u⁻¹*g))
    rwa [mul_inv_cancel_left]
  rintro ⟨x,m,e⟩
  have eq := (P.actual b c u (groupOf S) h.stable h.rep.1 x).mpr m
  rwa [e,mul_inv_cancel_left] at eq

theorem ambient {s : State (groupOf S)}
    (ok : (reply s).Correct (fun x => h.live.move x b.times = P.target b c u)) :
    (reply (Records.shift u (Sims.push (groupOf S).subtype s))).Correct (P.Exact b c) := by
  intro g
  rw [Records.shift_eq,Sims.push_iff,h.exists_live]
  exact exists_congr fun x => and_congr_left' (ok x)

end CoarseAnswer
end Action
end QIso.Shifts
