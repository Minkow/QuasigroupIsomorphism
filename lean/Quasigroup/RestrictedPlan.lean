import Quasigroup.QueryPlan
import Quasigroup.RecordProcedures
import Quasigroup.StateTest

/-! A query list compiled for one group also works on any
subcoset of its starting goal. All capacity estimates persist.
This permits sequential equations without recomputing the flags. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u v
variable {G : Type u} [Group G] {A B : Goal G} {q : Query G}
  {P : List (Query G)} {member : G → List G → Bool}
  (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)

theorem Plan.inside (p : Plan A B P) (t : G) : B.accepts t → A.accepts t := by
  induction p with
  | nil => exact id
  | cons l _ k => exact fun h => l.subset t (k h)

include ok

theorem step_raw (q : Query G) (r : G) (S : List G) (g : G) :
    (reply (step member q (some (r,S)))).denotes g ↔
    (reply (findState S q.hom (fun t => q.target (r*t)) q.bound)).denotes (r⁻¹*g) := by
  unfold step findState
  dsimp only
  cases e : (tour q.hom S q.bound).find? (fun x => q.target (r*x)) with
  | none => exact Iff.rfl
  | some t =>
    let T := raw q.hom S (tour q.hom S q.bound)
    change (r*t)⁻¹*g ∈ groupOf (select member T) ↔ t⁻¹*(r⁻¹*g) ∈ groupOf T
    rw [Short.generates ok,mul_inv_rev,mul_assoc]

theorem Link.restricted (l : Link A B q) (s : State G)
    (inside : ∀ g, (reply s).denotes g → A.accepts g) (g : G) :
    (reply (step member q s)).denotes g ↔ (reply s).denotes g ∧ B.accepts g := by
  match s with
  | none => exact ⟨False.elim,And.left⟩
  | some (r,S) =>
    have hit := inside r (mem_coset.mpr ⟨1,(groupOf S).one_mem,mul_one _⟩)
    have le : groupOf S ≤ A.source := by
      intro t m
      have a := (A.cosets r hit (r*t)).mp (inside _ (mem_coset.mpr ⟨_,m,rfl⟩))
      rwa [inv_mul_cancel_left] at a
    have small : Small (groupOf S) B.source q.bound :=
      fun T sub h => l.capacity T (fun t m => le (sub t m)) h
    have h := findState_correct S q.hom (fun t => q.target (r*t)) q.bound
      (P := fun t => B.accepts (r*t)) l.hom (fun _ _ => l.target _)
      (fun t _ ht k _ => by
        change B.accepts (r*k) ↔ _
        rw [B.cosets (r*t) ht,mul_inv_rev,mul_assoc,inv_mul_cancel_left]) small
    rw [step_raw ok,←h]
    change (r⁻¹*g ∈ groupOf S ∧ B.accepts (r*(r⁻¹*g))) ↔ _
    rw [mul_inv_cancel_left]
    rfl

theorem Plan.restricted (p : Plan A B P) (s : State G)
    (inside : ∀ g, (reply s).denotes g → A.accepts g) (g : G) :
    (reply (run member s P)).denotes g ↔ (reply s).denotes g ∧ B.accepts g := by
  induction p generalizing s with
  | nil => exact ⟨fun h => ⟨h,inside _ h⟩,And.left⟩
  | @cons A D B q T l tailPlan ih =>
    have eq := l.restricted ok s inside
    change (reply (run member (step member q s) T)).denotes g ↔ _
    rw [ih _ (fun t h => ((eq t).mp h).2),eq,and_assoc]
    refine and_congr_right fun _ => ⟨And.right,fun h => ⟨?_,h⟩⟩
    exact tailPlan.inside g h

end QIso.Schreier
