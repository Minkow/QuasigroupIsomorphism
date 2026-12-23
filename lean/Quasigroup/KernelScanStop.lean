import Quasigroup.KernelScanTerms

/-! The same logarithmic order allowance that bounds the perfect residue also bounds the derived length of any soluble normal subgroup. No separate stopping parameter is supplied. -/
set_option autoImplicit false
namespace QIso.KernelScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C W : Type u} [Group C] [Group W]
    {b t : ℕ} {Q : Finset ℕ}
set_option maxHeartbeats 720000
variable {H : Subgroup G} {member : G → List G → Bool} {S T : List G}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
open NormalList
variable [Finite G] (room : Nat.card G < 2^(b+1)) (gen : groupOf S = ⊤)

include room in
theorem enough (ends : derived H t = ⊥) : derived H b = ⊥ := by
  have w := Separation.stable H ((Nat.card_le_card_of_injective H.subtype
    H.subtype_injective).trans_lt room)
  exact (w.stays t).symm.trans (by rw [←remains,add_comm,remains,ends,still_bot])

include room ok gen in
theorem correct (n : ℕ) (T : List G) [(groupOf T).Normal]
    (ends : derived (groupOf T) n = ⊥) (small : 2^T.length ≤ Nat.card G) :
    Valid (groupOf T) b (chain member S b n T) := by
  induction n generalizing T with
  | zero =>
    change groupOf T = ⊥ at ends
    rw [chain,ends]
    exact vacuous b
  | succ n ih =>
    rw [chain]
    split
    · rename_i s
      rw [(clear_iff ok T).mp s]
      exact vacuous b
    · rename_i s
      obtain ⟨h,m⟩ := NormalList.step ok gen room T
      haveI : (groupOf (derive member S b T)).Normal := by rw [h]; infer_instance
      have v := ih _ (by rw [h,←shift]; exact ends) m
      rw [h] at v
      exact v.prepend rfl (mt (clear_iff ok T).mpr s)
        (Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
          (small.trans_lt room)))

def generate (member : G → List G → Bool) (S : List G) (b : ℕ) (T : List G) :=
  chain member S b b (select member T)

include room ok gen in
theorem generated [H.Normal] (e : groupOf T = H) (ends : derived H t = ⊥) :
    Valid H b (generate member S b T) := by
  have v := (generates ok T).trans e
  haveI : (groupOf (select member T)).Normal := by rw [v]; infer_instance
  have k := correct ok room gen b (select member T) (by rw [v]; exact enough room ends)
    ((short ok T).trans (in_G _))
  rwa [v] at k

end QIso.KernelScan

