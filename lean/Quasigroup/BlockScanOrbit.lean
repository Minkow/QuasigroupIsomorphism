import Quasigroup.BlockScanMotion
import Quasigroup.SmallMoveOrbit

/-! Read an entire nonzero orbit from group generators. Irreducibility ensures that every such orbit spans the space. -/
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

def points (S : List G) (x : V) := Records.points S (Fintype.card V) x

theorem points_iff [Finite G] {S : List G} (gen : groupOf S = ⊤) :
    y ∈ (points S x).toFinset ↔ ∃ g : G, g • x = y := by
  have bound : Nat.card (MulAction.orbit (groupOf S) x) ≤ Fintype.card V :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq
      Nat.card_eq_fintype_card
  have ok := Bool.eq_false_iff.mpr (mt (Records.large_iff S (Fintype.card V) x).mp
    (not_lt.mpr bound))
  rw [List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨g,e⟩ := Records.reached _ _ _ h
    exact ⟨g.val,e⟩
  · rintro ⟨g,rfl⟩
    exact Records.all_reached _ _ _ ok ⟨⟨g,gen.ge (Subgroup.mem_top _)⟩,rfl⟩

structure Frame (p : ℕ) [Fact p.Prime] [Module (ZMod p) V]
    (G : Type u) [Group G] [DistribMulAction G V] (L : List V) : Prop where
  nonempty : L.toFinset.Nonempty
  nz : 0 ∉ L.toFinset
  motion : ∀ g : G, send g L.toFinset = L.toFinset
  trans : ∀ x ∈ L.toFinset, ∀ y ∈ L.toFinset, ∃ g : G, g • x = y
  spans : span (ZMod p) (L.toFinset : Set V) = ⊤

theorem frame [Finite G] {S : List G} (gen : groupOf S = ⊤)
    (irr : ¬ Reducible (⊤ : Subgroup G) p V) (nx : x ≠ 0) : Frame p G (points S x) := by
  let A := (points S x).toFinset
  have a : x ∈ A := (points_iff gen).mpr ⟨1,one_smul ..⟩
  have b (g : G) : send g A = A := by
    ext y
    obtain ⟨z,rfl⟩ := MulAction.surjective g y
    rw [send_mem,points_iff gen,points_iff gen]
    constructor
    · rintro ⟨h,rfl⟩
      exact ⟨g*h,mul_smul ..⟩
    · rintro ⟨h,k⟩
      exact ⟨g⁻¹*h,by rw [mul_smul,k,inv_smul_smul]⟩
  refine ⟨⟨x,a⟩,?_,b,?_,?_⟩
  · intro h
    obtain ⟨g,e⟩ := (points_iff gen).mp h
    exact nx (MulAction.injective g (e.trans (smul_zero g).symm))
  · intro y m z n
    obtain ⟨g,rfl⟩ := (points_iff gen).mp m
    obtain ⟨h,rfl⟩ := (points_iff gen).mp n
    exact ⟨h*g⁻¹,by rw [mul_smul,inv_smul_smul]⟩
  · by_contra k
    refine irr ⟨span (ZMod p) (A : Set V),?_,?_,k⟩
    · intro g y h
      have q := send_span (A := A) (p := p) (x := y) g.val h
      rw [b] at q
      exact q
    · intro e
      exact nx (show x ∈ (⊥ : Submodule (ZMod p) V) from e ▸ (show x ∈ span (ZMod p) (A : Set V) from subset_span a))

end QIso.BlockScan

