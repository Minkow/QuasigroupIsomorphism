import Quasigroup.LiftGroup
import Quasigroup.RecordProcedures

/-! The generator list of a nonempty answer lies in the projected
subgroup as a consequence of the semantics of that answer. Thus
the lifting procedure need only be specified on that image. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {C : Type v} [Group C] {S : List G}
  {f : G →* C}

namespace Exact
variable {L : Lifter G C} {R : List C} {u : C} {s : State C} {P : C → Prop}

theorem within
    (h : (reply (some (u,R))).Correct (fun c => c ∈ (groupOf S).map f ∧ P c)) :
    u ∈ (groupOf S).map f ∧ groupOf R ≤ (groupOf S).map f := by
  have m := (Reply.contains h).1
  refine ⟨m,fun c k => ?_⟩
  have t := ((h (u*c)).mpr (mem_coset.mpr ⟨_,k,rfl⟩)).1
  simpa only [inv_mul_cancel_left] using ((groupOf S).map f).mul_mem
    (((groupOf S).map f).inv_mem m) t

variable (ok : Exact L f S)
include ok

theorem pull (good : (reply s).Correct (fun c => c ∈ (groupOf S).map f ∧ P c)) :
    (reply (L.pull s)).Correct (fun g => g ∈ groupOf S ∧ P (f g)) := by
  have same (g : G) : g ∈ groupOf S ∧ P (f g) ↔ g ∈ groupOf S ∧ (reply s).denotes (f g) := by
    rw [←good]
    exact and_congr_right fun m => ⟨fun p => ⟨Subgroup.mem_map_of_mem f m,p⟩,And.right⟩
  intro g
  refine (same g).trans ?_
  match s with
  | none => exact ⟨And.right,False.elim⟩
  | some (u,R) =>
    obtain ⟨hu,le⟩ := within good
    obtain ⟨m,e⟩ := ok.lift u hu
    change (g ∈ groupOf S ∧ u⁻¹*f g ∈ groupOf R) ↔ (L.back u)⁻¹*g ∈ groupOf (L.lifts R)
    rw [ok.lifts_eq le,Subgroup.mem_inf,Subgroup.mem_comap,map_mul,map_inv,e]
    refine and_congr_left fun _ => ⟨fun a => (groupOf S).mul_mem ((groupOf S).inv_mem m) a,
      fun a => ?_⟩
    simpa only [mul_inv_cancel_left] using (groupOf S).mul_mem m a

theorem shifted (r : G)
    (good : (reply s).Correct (fun c => c ∈ groupOf (S.map f) ∧ P c)) :
    (reply (Records.shift r (L.pull s))).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ P (f (r⁻¹*g))) := by
  rw [project] at good
  intro g
  rw [Records.shift_eq,←ok.pull good]
  rfl

end Exact

omit [Group G] [Group C] in
theorem Lifter.size (L : Lifter G C) {s : State C} {t : G} {T : List G}
    (hit : L.pull s = some (t,T)) :
    ∃ c R, s = some (c,R) ∧ T.length = L.kernel.length + R.length := by
  match s with
  | none => contradiction
  | some (c,R) =>
    have e : L.lifts R = T := (Prod.mk.inj (Option.some.inj hit)).2
    exact ⟨c,R,rfl,by rw [←e,lifts,List.length_append,List.length_map]⟩

end QIso.Sims
