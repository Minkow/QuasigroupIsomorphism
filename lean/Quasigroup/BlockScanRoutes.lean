import Quasigroup.BlockScanChart

/-! Use the orbit representatives already obtained while listing points. One representative per part identifies all block spaces with the block containing the starting point. -/
set_option autoImplicit false
namespace QIso.BlockScan
open Module Submodule
universe u v w
variable {p : ℕ} [Fact p.Prime] {V : Type v} [AddCommGroup V]
    [Module (ZMod p) V] [DecidableEq V]
    {x y : V} {A B O : Finset V}
set_option maxHeartbeats 430000

variable {G : Type u} [Group G] [DistribMulAction G V]
    {L : List V} {C : Finset V}

open Short CyclicScan
variable [Fintype V]

def route (T : List G) (x : V) (i : Label L) :=
  (T.find? fun g => decide (g • x ∈ i.val)).getD 1

def tour (S : List G) (x : V) := Records.capped S (Fintype.card V) x

theorem reaches {S : List G} (i : Label (points S x)) :
    route (tour S x) x i • x ∈ i.val := by
  obtain ⟨z,m,rfl⟩ := witness i
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  rw [route]
  cases e : List.find? (fun t => decide (t • x ∈ (tag m).val)) (tour S x) with
  | none =>
    have h := List.find?_eq_none.mp e g k
    simp [tagged m] at h
  | some t => simpa only [decide_eq_true_eq] using List.find?_some e

namespace Frame
variable (F : Frame p G L)
include F

theorem routed (m : x ∈ L.toFinset) (T : List G)
    (hits : ∀ i : Label L, route T x i • x ∈ i.val) (i : Label L) :
    F.perm (route T x i) (tag m) = i := by
  refine (F.unique _ ?_).symm.trans (F.unique i (hits i))
  exact (send_mem _).mpr (tagged m)

theorem carries_back {i j : Label L} {g : G} (e : F.perm g i = j)
    (h : x ∈ block p j) : g⁻¹ • x ∈ block p i := by
  subst j
  have t : F.perm g⁻¹ (F.perm g i) = i := (F.perm g).left_inv _
  exact t ▸ (F.carried g⁻¹ _ h)

def shift (g : G) (i j : Label L) (e : F.perm g i = j) : space p i ≃ₗ[ZMod p] space p j where
  toFun x := ⟨g • x.val,(space_eq p j).ge
    (e ▸ F.carried g i ((space_eq p i).le x.property))⟩
  invFun y := ⟨g⁻¹ • y.val,(space_eq p i).ge
    (F.carries_back e ((space_eq p j).le y.property))⟩
  left_inv _ := Subtype.ext (inv_smul_smul _ _)
  right_inv _ := Subtype.ext (smul_inv_smul _ _)
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' a x := Subtype.ext
    (map_smul ((Tensor.SmallSlot.action G V g).toAddMonoidHom.toZModLinearMap p) a x.val)

end Frame

end QIso.BlockScan

