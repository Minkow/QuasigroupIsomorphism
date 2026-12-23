import Quasigroup.MaskMeterSame

/-! Sum measured costs over coset branches. Compression uses the very same generating lists as the original routine. -/
set_option autoImplicit false
namespace QIso.MaskMeter
open Short Schreier Glue Soluble
universe u v w z r
variable {G : Type u} {X : Type v} {k : ℕ}
set_option maxHeartbeats 480000

variable [Group G]
theorem collect {Y : Type w} (a b : Y → Outcome G) (h : ∀ y, Same k (a y) (b y)) (L : List Y) :
    Same k (gather (L.map a)) (gather (L.map b)) := by
  constructor
  · simp only [gather,List.map_map]
    exact congrArg Records.join (List.map_congr_left fun x _ => (h x).eq)
  · simp only [gather,List.map_map]
    exact congrArg (1+·) (congrArg List.sum (List.map_congr_left fun x _ => (h x).nodes))
  · simp only [gather,List.map_map]
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add (h x).cost ih

theorem split {f g : Routine G X} (h : Follows k f g) (u : G) (B : Plan G X) :
    Same k (Soluble.divide f u B) (Soluble.divide g u B) :=
  collect (Soluble.branch f u B) (Soluble.branch g u B) (fun _ => seq h _ _) B.reps

omit [Group G] in
theorem trim {f g : Routine G X} (h : Follows k f g) (member : G → List G → Bool) :
    Follows k (economical member f) (economical member g) := by
  intro u S U
  have a := h u (select member S) U
  exact ⟨congrArg (shrink member) a.eq,a.nodes,a.cost⟩

end QIso.MaskMeter

