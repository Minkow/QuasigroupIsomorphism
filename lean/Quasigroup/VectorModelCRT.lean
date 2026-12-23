import Quasigroup.ShiftCRT
import Quasigroup.VectorModelDeck
import Quasigroup.PrimeCap

/-! Read a primary coordinate by reducing the least residue. Pairwise coprimality and the existence of projectors enter only the proof. -/
set_option autoImplicit false
namespace QIso.VectorModel
open Short Shifts FlagScan Separation
universe u v w
variable {K : Type} [Fintype K] {m : K → ℕ}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 140000

def project (m : K → ℕ) (i : K) : ZMod (∏ k, m k) →+ ZMod (m i) :=
  (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i))).toAddMonoidHom

theorem project_eq [NeZero (∏ k, m k)] (h : Pairwise fun i j => (m i).Coprime (m j)) :
    project m = CRT.read m h := by
  funext i
  apply AddMonoidHom.ext
  intro x
  have e (a : ℕ) : project m i a = CRT.read m h i a := by
    change ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (ZMod (m i)) (a : ZMod (∏ k, m k)) =
      ZMod.prodEquivPi m h (a : ZMod (∏ k, m k)) i
    rw [map_natCast,map_natCast]
    rfl
  simpa only [ZMod.natCast_zmod_val] using e x.val

theorem split [NeZero (∏ k, m k)] (h : Pairwise fun i j => (m i).Coprime (m j)) :
    Nonempty (Split (project m)) := by
  rw [project_eq h]
  exact ⟨CRT.system m h⟩

def residues (k : ℕ) [NeZero k] : Deck (ZMod k) where
  dec := inferInstance
  entries := (List.range k).map Nat.cast
  all a := List.mem_map.mpr ⟨a.val,List.mem_range.mpr (ZMod.val_lt a),ZMod.natCast_zmod_val a⟩
  once := by
    apply List.Nodup.of_map ZMod.val
    rw [List.map_map]
    have e : (List.range k).map (ZMod.val ∘ (Nat.cast : ℕ → ZMod k)) = List.range k := by
      refine Eq.trans (List.map_congr_left (l := List.range k) (g := id) ?_) ?_
      · intro i t
        exact (ZMod.val_natCast k i).trans (Nat.mod_eq_of_lt (List.mem_range.mp t))
      · exact List.map_id _
    rw [e]
    exact List.nodup_range

end QIso.VectorModel

