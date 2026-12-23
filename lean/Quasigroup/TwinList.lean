import Quasigroup.TwinReindex
import Quasigroup.LiftGroup
import Quasigroup.SignedRootList

/-! Carry generators through embeddings. The list for a rectangle
is a concatenation, so its length is additive in the two input lengths. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


open Short

structure Generators (A : Type*) [Group A] where
  list : List A
  generate : groupOf list = ⊤

namespace Generators
variable (U : Generators A) (V : Generators B)

theorem image (f : A →* G) : groupOf (U.list.map f) = f.range := by
  rw [Sims.project,U.generate]
  ext g
  simp only [mem_map,mem_top,true_and,MonoidHom.mem_range]

def product : Generators (A × B) where
  list := U.list.map (MonoidHom.inl A B) ++ V.list.map (MonoidHom.inr A B)
  generate := by
    rw [Signed.joined_lists,U.image,V.image]
    apply eq_top_iff.mpr
    rintro ⟨a,b⟩ _
    have x : (a,(1:B)) ∈ (MonoidHom.inl A B).range := ⟨a,rfl⟩
    have y : ((1:A),b) ∈ (MonoidHom.inr A B).range := ⟨b,rfl⟩
    simpa using ((MonoidHom.inl A B).range ⊔ (MonoidHom.inr A B).range).mul_mem
      (mem_sup_left x) (mem_sup_right y)

theorem length : (U.product V).list.length = U.list.length + V.list.length := by
  simp only [product,List.length_append,List.length_map]
end Generators

def Pair.ofProduct (e : G ≃* A × B) : Pair G A B where
  x := (MonoidHom.fst A B).comp e.toMonoidHom
  y := (MonoidHom.snd A B).comp e.toMonoidHom
  left a := ⟨e.symm (a,1),congrArg Prod.fst (e.apply_symm_apply (a,1))⟩
  right b := ⟨e.symm (1,b),congrArg Prod.snd (e.apply_symm_apply (1,b))⟩
  faithful _ h k := e.injective ((show e _ = 1 from Prod.ext h k).trans (map_one e).symm)

theorem Pair.ofProduct_full (e : G ≃* A × B) : (Pair.ofProduct e).Full := by
  intro a b
  have d := e.apply_symm_apply (a,b)
  exact ⟨e.symm (a,b),congrArg Prod.fst d,congrArg Prod.snd d⟩

end QIso.Twins
