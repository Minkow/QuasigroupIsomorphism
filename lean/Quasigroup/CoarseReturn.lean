import Quasigroup.CoarseRestrict

/-! Combine arbitrary solvers for the primary system with the
coordinate searches in the original translation subgroup. -/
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

variable {N : Subgroup G} (d : P.Layer N) [DecidableEq R]
  (L : List b.Open) (cap : ℕ) (T : List N) (member : G → List G → Bool)
  (s : State (groupOf S))

def subMember (x : groupOf S) (U : List (groupOf S)) := member x.val (U.map (groupOf S).subtype)

def corrected :=
  Repair.compute (N.subgroupOf (groupOf S)) (h.live.error b.times) L cap
    (T.map (inSub (h.below d))) (subMember member) (P.target b c u - b.times) s

def back := Records.shift u (Sims.push (groupOf S).subtype (h.corrected d L cap T member s))

variable (ok : ∀ g U, member g U = true ↔ g ∈ groupOf U)
include ok

theorem recovered [N.Normal] [Finite R] [Fintype K] (split : Split φ)
    (gen : groupOf T = ⊤) (all : ∀ i, i ∈ L) (bound : Nat.card R ≤ cap)
    (exact : (reply s).Correct (h.live.System b.times (P.target b c u) φ)) :
    (reply (h.back d L cap T member s)).Correct (P.Exact b c) :=
  h.ambient ((h.layer d).repair_system L cap _ (subMember member)
    (Sims.member_subtype ok (groupOf S)) (inSub_all (h.below d) T gen) all bound
    split b.times (P.target b c u) s exact)

theorem back_size [Finite G] (small : compressed s) {x : G} {U : List G}
    (e : h.back d L cap T member s = some (x,U)) :
    2^U.length ≤ Nat.card (groupOf S) * Nat.card (N.subgroupOf (groupOf S)) := by
  unfold back at e
  match t : h.corrected d L cap T member s with
  | none => rw [t] at e; contradiction
  | some (y,Y) =>
    rw [t] at e
    change some (u*y.val,Y.map (groupOf S).subtype) = some (x,U) at e
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    rw [List.length_map]
    exact Repair.order _ _ L cap _ _ (Sims.member_subtype ok (groupOf S)) _ s small t

end CoarseAnswer
end Action
end QIso.Shifts
