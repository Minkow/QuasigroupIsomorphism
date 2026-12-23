import Quasigroup.KeySpaceBasis
import Quasigroup.NumberWords
import Quasigroup.CyclicFieldInverse

/-! Code all coefficient tuples in the computed basis. Their number is exactly the size of the selected module, including in nonprime fields. -/
set_option autoImplicit false
namespace QIso.KeySpace
open Module Submodule CyclicField
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (D : Data G X)
    {Y : Type v} [AddCommGroup Y] {K : Type w} [Field K] [Module K Y]
    {ρ : G →* AddAut Y} (M : Data.Model D Y K ρ)
set_option maxHeartbeats 650000

open Numbering

theorem key_words {t : ℕ} (a : Fin t → D.V) :
    a ∈ words D.keys t ↔ ∃ b : Fin t → K, M.code ∘ b = a := by
  induction t with
  | zero =>
    constructor
    · intro _
      exact ⟨Fin.elim0,funext fun i => Fin.elim0 i⟩
    · intro _
      exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ t ih =>
    rw [words]
    constructor
    · intro h
      obtain ⟨x,m,u⟩ := List.mem_flatMap.mp h
      obtain ⟨b,n,rfl⟩ := List.mem_map.mp u
      obtain ⟨c,rfl⟩ := (M.all _).mp m
      obtain ⟨d,rfl⟩ := (ih _).mp n
      refine ⟨Fin.cons c d,?_⟩
      funext i
      cases i using Fin.cases <;> simp
    · rintro ⟨b,rfl⟩
      refine List.mem_flatMap.mpr ⟨M.code (b 0),M.mem _,List.mem_map.mpr
        ⟨M.code ∘ Fin.tail b,(ih _).mpr ⟨_,rfl⟩,?_⟩⟩
      funext i
      cases i using Fin.cases <;> simp [Fin.tail]

abbrev Tuple := Fin (dim D) → D.V
def tuples := words D.keys (dim D)

include M in
theorem tuple_count : (tuples D).length = D.table.entries.length := by
  letI := D.table.present
  letI : Finite K := Finite.of_injective _ M.injective
  letI : Finite Y := Finite.of_surjective _ M.e.surjective
  rw [tuples,word_count,Data.keys,List.length_map,dim_eq D M,D.table.size,
    ← Nat.card_eq_fintype_card,Nat.card_congr M.e.toEquiv,
    Module.natCard_eq_pow_finrank (K := K),← M.count,← M.rank]
  rfl

end QIso.KeySpace

