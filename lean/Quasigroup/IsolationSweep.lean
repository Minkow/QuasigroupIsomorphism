import Quasigroup.IsolationTour
import Quasigroup.OrbitVisits

/-! Run the coset search using any known index bound. Its ordinary lists agree entry by entry with the proof-carrying tour. -/
set_option autoImplicit false
namespace QIso.Isolation
open Short Schreier Subgroup
universe u v w
variable {G : Type u} [Group G] {test : G → Bool} {S : List G} {b n : ℕ}
  {member : G → List G → Bool} {H : Subgroup G}

def sweep (test : G → Bool) (S : List G) (member : G → List G → Bool) (b : ℕ) :
    List G × List G :=
  let R := tour test S b
  (R,select member (raw test S R))

def Tour.lists (F : Tour H b) : List G × List G := (F.reps,F.keys.map H.subtype)

theorem as_keys (e : groupOf S = H) : (asKeys e).map H.subtype = S := by
  rw [asKeys,List.map_map]
  change S.attach.map Subtype.val = S
  simp

variable [Finite G] (gen : groupOf S = ⊤) (ok : ∀ g, test g = true ↔ g ∈ H)
    (yes : ∀ g L, member g L = true ↔ g ∈ groupOf L) (bound : H.index ≤ b)

theorem resolve_pair {a b : Prop} {C : Sort u} (f : a → b → C) (h : a ∧ b) :
    @And.casesOn a b (fun _ => C) h f = f h.1 h.2 := by cases h; rfl

theorem reps_eq : (traverse gen ok yes bound).reps = tour test S b := by
  rw [traverse,resolve_pair]

theorem sweep_eq (h : b ≤ n) :
    sweep test S member n = (traverse gen ok yes bound).lists := by
  have u : (tour test S b).length ≤ b := (reps_eq gen ok yes bound) ▸ (traverse gen ok yes bound).few
  rw [sweep,extend_tour u h,Tour.lists,traverse,resolve_pair]
  dsimp only
  rw [as_keys]

include gen ok yes bound in
theorem sweep_cost (h : b ≤ n) :
    trialCost test S n ≤ (n+1)*(2*S.length*b*b) ∧
    (raw test S (tour test S n)).length ≤ 2*S.length*b := by
  have u : (tour test S b).length ≤ b := (reps_eq gen ok yes bound) ▸ (traverse gen ok yes bound).few
  have v : (tour test S n).length ≤ b := by rw [extend_tour u h]; exact u
  exact ⟨scan_cost v,by rw [raw_count]; exact Nat.mul_le_mul_left _ v⟩

end QIso.Isolation

