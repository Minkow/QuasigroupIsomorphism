import Quasigroup.RefuteWords
import Quasigroup.RefuteSize

/-! The verifier takes integers only. An incomplete prefix, an unread suffix or an out-of-range command cannot be an accepted encoding of the produced proof. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable (P Q : Table (Fin n))

def prove := (stream (standard n) P Q n).map encode

def verify (xs : List ℕ) :=
  match xs.mapM (parse n) with
  | none => false
  | some v => checked (standard n) P Q n v

theorem restore (v : Code (Fin n)) :
    (v.map encode).mapM (parse n) = some v := by
  induction v with
  | nil => rfl
  | cons a v h => simp [List.mapM_cons,parse_encode,h]

theorem valid {xs : List ℕ} (v : verify P Q xs = true) : ¬ ∃ g, P.Iso Q g := by
  unfold verify at v
  split at v
  · contradiction
  exact sound _ _ _ v

theorem self_test : verify P Q (prove P Q) = true ↔ ¬∃ g, P.Iso Q g := by
  rw [verify,prove,restore]
  have h := generated (standard n) P Q
  rw [Fintype.card_fin] at h
  exact h

theorem iff_certificate : (∃ xs, verify P Q xs = true) ↔ ¬ ∃ g, P.Iso Q g :=
  ⟨fun ⟨_,v⟩ => valid P Q v,fun v => ⟨_,(self_test P Q).mpr v⟩⟩

theorem weight : (prove P Q).length ≤ (Miller.solve P Q).nodes ∧
    ∀ i ∈ prove P Q, i < 2^((n.log2+1)*2) := by
  rw [prove,List.length_map]
  refine ⟨tokens P Q,?_⟩
  intro i h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  exact bits a

theorem negative [NeZero n] (e : (Miller.solve P Q).state = none) :
    verify P Q (prove P Q) = true ∧ (prove P Q).length ≤ (n+1)*n^(n.log2+1) ∧
    ∀ i ∈ prove P Q, i < 2^((n.log2+1)*2) :=
  ⟨(self_test P Q).mpr ((Miller.rejects P Q).mp e),
    (weight P Q).1.trans (Miller.specification P Q).2.2.2,(weight P Q).2⟩

end QIso.Refute

