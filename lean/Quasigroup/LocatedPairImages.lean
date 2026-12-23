import Quasigroup.LocatedPair

/-! Guess each retained orbit inside its prescribed old block. A source orbit meeting both blocks is assigned to the first one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage
variable (H : Stage P) (A B : Finset H.Orbits) (K : Stage Q) (U V : Finset K.Orbits)
  {c : ℕ}

abbrev Kept := Fin (H.short (A ∪ B)).length

def selectTarget (i : H.Kept A B) : Finset K.Orbits :=
  if (H.short (A ∪ B)).get i ∈ A then U else V

abbrev Offers := (i : H.Kept A B) → ↥(H.selectTarget A B K U V i)

omit [Fintype β] in
theorem options (u : U.card ≤ 2^c) (v : V.card ≤ 2^c) :
    Fintype.card (H.Offers A B K U V) ≤ (2^c)^(H.short (A ∪ B)).length := by
  unfold Offers
  rw [Fintype.card_pi]
  have low (i : H.Kept A B) : Fintype.card ↥(H.selectTarget A B K U V i) ≤ 2^c := by
    rw [Fintype.card_coe,selectTarget]
    split <;> assumption
  apply le_trans (prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => low i))
  simp [Kept]

omit [Fintype β] in
theorem cover_offers (f : H.Arrow K) (l : A.image f.action = U) (r : B.image f.action = V) :
    ∃ j : H.Offers A B K U V, ∀ i, (j i).val = f.action ((H.short (A ∪ B)).get i) := by
  have a (i : H.Kept A B) :
      f.action ((H.short (A ∪ B)).get i) ∈ H.selectTarget A B K U V i := by
    unfold selectTarget
    split
    next yes => exact l ▸ mem_image_of_mem f.action yes
    next no =>
      have k := H.short_sub (A ∪ B) (List.mem_toFinset.mpr (List.get_mem _ i))
      exact r ▸ mem_image_of_mem f.action ((mem_union.mp k).resolve_left no)
  exact ⟨fun i => ⟨_,a i⟩,fun _ => rfl⟩

omit [Fintype β] in
theorem options_price (u : U.card ≤ 2^c) (v : V.card ≤ 2^c) :
    Real.logb 2 (Fintype.card (H.Offers A B K U V)) ≤ H.gain (A ∪ B)*c :=
  (logCount_mono (H.options A B K U V u v)).trans (H.short_price _ c)

end Stage

end QIso.Geometry

