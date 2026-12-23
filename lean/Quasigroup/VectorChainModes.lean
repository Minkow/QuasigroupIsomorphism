import Quasigroup.VectorModelCRT
import Quasigroup.PrimeDerived
import Quasigroup.LayerModuliChain

/-! The prime index set can be scanned in increasing order, including the empty case. Every primary cyclic group has an explicit residue deck. -/
set_option autoImplicit false
namespace QIso.VectorChain
open Short Shifts FlagScan Separation VectorModel
universe u
variable {G : Type u} [Group G] {H N : Subgroup G} {S : List G}
    {P : Finset ℕ} {d : ℕ} (cap : Cap P d)
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 140000

def primes (P : Finset ℕ) : Deck ↥P where
  dec := inferInstance
  entries := (Finset.univ : Finset ↥P).sort (· ≤ ·)
  all i := (Finset.mem_sort _).mpr (Finset.mem_univ i)
  once := Finset.sort_nodup _ _

variable (q : ℕ)
include cap

theorem units : ∀ i, NeZero (LayerModuli.parts P d q i) := fun i => ⟨(LayerModuli.positive cap q i).ne'⟩

theorem order : NeZero (∏ i, LayerModuli.parts P d q i) :=
  ⟨(Finset.prod_pos (fun i _ => LayerModuli.positive cap q i)).ne'⟩

theorem price : (∑ i, Nat.card (ZMod (LayerModuli.parts P d q i))) ≤ P.card*d := by
  simpa only [Nat.card_zmod] using LayerModuli.width cap q

def decks : ∀ i, Deck (ZMod (LayerModuli.parts P d q i)) :=
  fun i => @residues _ (units cap q i)

def digits : Adic.PrimePowers (LayerModuli.parts P d q) d where
  p := Subtype.val
  e := LayerModuli.digits P d q
  prime i := ⟨LayerModuli.prime cap q i⟩
  eqn := LayerModuli.prime_power cap q
  bound := LayerModuli.bounded cap q

end QIso.VectorChain

