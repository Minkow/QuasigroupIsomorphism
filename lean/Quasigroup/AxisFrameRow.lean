import Quasigroup.AxisFrameEnlarge
import Quasigroup.AxisFrameCompose

/-! A selected triple of disjoint small rows fits in three disjoint large rows. All other rows may be ignored in this step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisFrame
open Matrix Glue.Frame Module
universe u v w t s
variable {K : Type v} [Field K] {I : Type w}
    {N : Type t} {J : Type s}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

open Function
variable (e : J × I ↪ N)

def row (j : J) : I ↪ N := ⟨fun i => e (j,i),fun _ _ r => (Prod.mk.inj (e.injective r)).2⟩

theorem apart {a b : J} (ne : a ≠ b) (i j : I) : row e a i ≠ row e b j :=
  fun r => ne (Prod.mk.inj (e.injective r)).1

variable {U : Type u} [Fintype U] [Fintype N]

theorem rows (v : I ↪ U) (room : 3*Fintype.card U ≤ Fintype.card N)
    (t : Fin 3 ↪ J) :
    ∃ w : Fin 3 × U ↪ N, ∀ i, v.trans (row w i) = row e (t i) := by
  let source := (t.prodMap (Embedding.refl I)).trans e
  let toBig := (Embedding.refl (Fin 3)).prodMap v
  obtain ⟨w,h⟩ := enlarge source toBig (by rw [Fintype.card_prod,Fintype.card_fin]; exact room)
  exact ⟨w,fun i => Embedding.ext (fun j => h (i,j))⟩

def select {j k l : J} (x : j ≠ k) (y : j ≠ l) (z : k ≠ l) : Fin 3 ↪ J where
  toFun := ![j,k,l]
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm x,Ne.symm y,Ne.symm z]

end QIso.AxisFrame

