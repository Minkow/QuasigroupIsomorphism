import Quasigroup.OriginalDirections

/-! Every original class is contained in one small row. Its entire
generated subtable stays inside that same row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Rank Prefix
universe u v w
variable {α : Type u} [Fintype α] {Ω : Type v} [DecidableEq Ω]
    {X : Type w} [DecidableEq X] [Fintype X] {P : Table α} {A : Finset Ω}
    {s C M h r n b : ℕ} {D : Stable A s} {i : X ↪ ↥A} {B : Finset X}

namespace Stable

theorem source_row (F : ((D.onPart i).cut B).Scene h r n)
    (base : B.card ≤ b) (size : b+1 < s/5) (z : Set (((D.onPart i).cut B).Code h r)) :
    ∃ T : Finset Ω, T.card ≤ b+1 ∧ ∀ y ∈ F.sources z, (i y).val ∈ D.F T := by
  by_cases nonempty : (F.sources z).Nonempty
  · obtain ⟨x,hx⟩ := nonempty
    refine ⟨names i (insert x B),(names_size ..).le.trans
      ((card_insert_le _ _).trans (Nat.add_le_add_right base _)),?_⟩
    intro y hy
    have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have e := (F.label_test.mp eq).xy
    rw [cut_has,insert_union,empty_union] at e
    exact (D.component_has (Nat.div_le_self s 5) i
      ((card_insert_le _ _).trans_lt (by omega))).mp e
  exact ⟨∅,by simp,fun y hy => (nonempty ⟨y,hy⟩).elim⟩

theorem source_cap (F : ((D.onPart i).cut B).Scene h r n)
    (base : B.card ≤ b) (size : b+1 < s/5) (bound : D.Bounded C) (pos : 1 ≤ C)
    (z : Set (((D.onPart i).cut B).Code h r)) : (F.sources z).card ≤ C^(b+2) := by
  obtain ⟨T,len,inT⟩ := source_row F base size z
  apply le_trans _ ((bound T (by omega)).trans (Nat.pow_le_pow_right pos (by omega)))
  exact card_le_card_of_injOn (fun x => (i x).val) (fun _ h => inT _ h)
    ((Subtype.val_injective.comp i.injective).injOn)

theorem source_size (G : Region D.ambient i C b (s/6)) (base : B.card ≤ b) :
    A.card ≤ 2*C^2*((D.onPart i).cut B).active.card := by
  have k := G.length
  have hc := G.lower
  have eq : ((D.onPart i).cut B).Has ∅ = (D.onPart i).Has B :=
    funext fun _ => propext (by rw [cut_has,empty_union])
  rw [← Fintype.card_coe]
  exact active_count G.mass G.gap (by
    rw [eq]
    exact (G.span (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))

end Stable
namespace OrbitRows
variable (H : OrbitRows P D C M)

def generated (i : X ↪ ↥A) (Z : Finset X) :=
  univ.filter fun x => x ∈ P.gen {a | H.index a = H.root ∨ ∃ y ∈ Z, H.index a = (i y).val}

theorem generation_bound (F : ((D.onPart i).cut B).Scene h r n)
    (base : B.card ≤ b) (size : b+1 < s/5) (bound : D.Bounded C) (pos : 1 ≤ C)
    (z : Set (((D.onPart i).cut B).Code h r)) :
    (H.generated i (F.sources z)).card ≤ M*C^(b+3) := by
  obtain ⟨T,len,inT⟩ := Stable.source_row F base size z
  have cap : T.card ≤ s := by omega
  have all : H.generated i (F.sources z) ⊆ H.row T := by
    intro x hx
    apply P.gen_le (H.closed cap) _ (mem_filter.mp hx).2
    intro a ha
    apply H.mem.mpr
    rcases ha with eq|⟨y,hy,eq⟩
    · rw [eq]
      exact H.unit T cap
    rw [eq]
    exact inT _ hy
  rw [mul_comm M]
  exact (card_le_card all).trans ((H.upper bound cap).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right pos (by omega))))

end OrbitRows
end QIso.Geometry
