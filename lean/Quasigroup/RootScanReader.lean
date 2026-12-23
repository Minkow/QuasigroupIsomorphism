import Quasigroup.RootScanPacked
import Quasigroup.SiftMemo

/-! Use the vector table as a faithful permutation base. Preparing the reader materializes the strong generators once, independently of the subsequent membership requests. -/
set_option autoImplicit false
namespace QIso.RootScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {A : Type v} (L : Deck A)

def reader (R : List (Equiv.Perm A)) : Sims.Reader (Packed L) A :=
  letI := L.dec
  (Sims.memo L.entries L.entries.length (R.map (Packed.pack L).toMonoidHom)).reader

def query (R : Sims.Reader (Packed L) A) (g : Equiv.Perm A) :=
  letI := L.dec
  R.test (Packed.pack L g)

theorem reader_iff (R : List (Equiv.Perm A)) (g : Equiv.Perm A) :
    query L (reader L R) g = true ↔ g ∈ groupOf R := by
  letI := L.dec
  letI := L.present
  have a : Nat.card A ≤ L.entries.length := by rw [L.size,Nat.card_eq_fintype_card]
  rw [query,reader,Sims.memo_ok a (Packed.base L),Sims.project]
  exact Subgroup.mem_map_iff_mem (Packed.pack L).injective

theorem keys (R : List (Equiv.Perm A)) :
    (reader L R).keys.length ≤ L.entries.length^2 := by
  letI := L.dec
  rw [reader,Sims.kept,sq]
  exact Sims.prepare_keys _ _ _

end QIso.RootScan

