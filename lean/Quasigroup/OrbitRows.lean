import Quasigroup.SceneConstruction
import Quasigroup.Closure

/-! Translate closure rows on orbit names back to the elements of the
quasigroup. Outside intersections are controlled on orbit names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω]
    {P : Table α} {A : Finset Ω} {s C M : ℕ} {D : Stable A s}

def fibre (f : α → Ω) (z : Ω) := univ.filter fun x => f x = z

structure OrbitRows (P : Table α) (D : Stable A s) (C M : ℕ) where
  index : α → Ω
  root : Ω
  positive : 0 < M
  low : ∀ z, M ≤ (fibre index z).card
  high : ∀ z, (fibre index z).card ≤ C*M
  unit : ∀ S : Finset Ω, S.card ≤ s → root ∈ D.F S
  prod : ∀ S : Finset Ω, S.card ≤ s → ∀ x y, index x ∈ D.F S → index y ∈ D.F S →
    index (P.mul x y) ∈ D.F S
  left : ∀ S : Finset Ω, S.card ≤ s → ∀ x y, index y ∈ D.F S → index (P.mul x y) ∈ D.F S →
    index x ∈ D.F S
  right : ∀ S : Finset Ω, S.card ≤ s → ∀ x y, index x ∈ D.F S → index (P.mul x y) ∈ D.F S →
    index y ∈ D.F S

namespace OrbitRows
variable (H : OrbitRows P D C M) {S T : Finset Ω} {x y : Ω} {a : α}

def row (S : Finset Ω) := univ.filter fun x => H.index x ∈ D.F S

theorem mem : a ∈ H.row S ↔ H.index a ∈ D.F S := by simp [row]

theorem onto (z : Ω) : ∃ a, H.index a = z := by
  obtain ⟨a,ha⟩ := card_pos.mp (H.positive.trans_le (H.low z))
  exact ⟨a,(mem_filter.mp ha).2⟩

theorem closed (size : S.card ≤ s) : P.Closed ↑(H.row S) :=
  fun _ _ ha hb => H.mem.mpr (H.prod S size _ _ (H.mem.mp ha) (H.mem.mp hb))

theorem lower (size : S.card ≤ s) : M ≤ (H.row S).card := by
  refine (H.low H.root).trans (card_le_card ?_)
  intro a ha
  rw [H.mem,(mem_filter.mp ha).2]
  exact H.unit _ size

theorem upper (bounded : D.Bounded C) (size : S.card ≤ s) :
    (H.row S).card ≤ C^(S.card+2)*M := by
  have sub : H.row S ⊆ (D.F S).biUnion (fibre H.index) :=
    fun a ha => mem_biUnion.mpr ⟨H.index a,H.mem.mp ha,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  calc
    _ ≤ (D.F S).card*(C*M) := (card_le_card sub).trans
      (card_biUnion_le_card_mul _ _ _ (fun z _ => H.high z))
    _ ≤ C^(S.card+1)*(C*M) := Nat.mul_le_mul_right _ (bounded _ size)
    _ = _ := by rw [← mul_assoc,← pow_succ]

theorem mono (size : T.card ≤ s) (le : S ⊆ T) : H.row S ⊆ H.row T :=
  fun _ h => H.mem.mpr (D.mono size le (H.mem.mp h))

theorem within (size : T.card < s) (le : S ⊆ T) (hx : x ∈ D.F T) :
    H.row (insert x S) ⊆ H.row T := by
  have inc := D.mono ((card_insert_le x T).trans size) (insert_subset_insert x le)
  rw [D.fix size hx] at inc
  exact fun _ h => H.mem.mpr (inc (H.mem.mp h))

theorem twice (size : S.card < s) (fresh : x ∉ D.F S) :
    2*(H.row S).card ≤ (H.row (insert x S)).card := by
  have cap := (card_insert_le x S).trans size
  obtain ⟨a,ha⟩ := H.onto x
  exact P.doubling _ _ (H.closed size.le) (H.closed cap) (H.mono cap (subset_insert _ _))
    (x := a) (H.mem.mpr (ha.symm ▸ D.initial cap (mem_insert_self _ _)))
    (fun h => fresh (ha ▸ H.mem.mp h))

theorem disjoint_new (size : S.card+1 < s) (hx : x ∈ A) (hy : y ∈ A)
    (apart : y ∉ D.F (insert x S)) :
    H.row (insert x S) ∩ H.row (insert y S) ⊆ H.row S :=
  fun _ h => H.mem.mpr (D.separated size hx hy apart (mem_inter.mpr
    ⟨H.mem.mp (mem_inter.mp h).1,H.mem.mp (mem_inter.mp h).2⟩))

end OrbitRows
end QIso.Geometry
