import Quasigroup.TwinForcing

/-! Small-index embeddings compose by multiplying their prices.
This keeps subgroup types local to the individual restriction steps. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Twins
open Subgroup Moving
universe u v w t i j
variable {G : Type u} [Group G] {A : Type v} [Group A] {B : Type w} [Group B]
  {R : Subgroup A} {S : Subgroup B} {m n L k : ℕ}


structure Step (G A : Type*) [Group G] [Group A] (m : ℕ) where
  fn : A →* G
  inj : Function.Injective fn
  price : fn.range.index ≤ m

namespace Step
variable (F : Step G A m)

def inside (H : Subgroup G) {m : ℕ} (h : H.index ≤ m) : Step G H m :=
  ⟨H.subtype,H.subtype_injective,by rwa [H.range_subtype]⟩

def change (e : A ≃* G) : Step G A 1 :=
  ⟨e.toMonoidHom,e.injective,by
    rw [MonoidHom.range_eq_top_of_surjective _ e.surjective,index_top]⟩

def chain (J : Step A B n) : Step G B (m*n) where
  fn := F.fn.comp J.fn
  inj := F.inj.comp J.inj
  price := by
    rw [← MonoidHom.map_range,index_map_of_injective _ F.inj,mul_comm]
    exact Nat.mul_le_mul F.price J.price

def widen (h : m ≤ n) : Step G A n := ⟨F.fn,F.inj,F.price.trans h⟩

def toDomain : F.fn.range ≃* A := (MonoidHom.ofInjective F.inj).symm

theorem toDomain_apply (g : F.fn.range) : F.fn (F.toDomain g) = g.val :=
  congrArg Subtype.val ((MonoidHom.ofInjective F.inj).apply_symm_apply g)

def rectangle (R : Subgroup A) (S : Subgroup B) {m n : ℕ}
    (r : R.index ≤ m) (s : S.index ≤ n) : Step (A × B) (R × S) (m*n) where
  fn := R.subtype.prodMap S.subtype
  inj := fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  price := by
    have eq : (R.subtype.prodMap S.subtype).range = R.prod S := by
      ext g
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x.1.property,x.2.property⟩
      intro h
      exact ⟨(⟨g.1,h.1⟩,⟨g.2,h.2⟩),rfl⟩
    rw [eq,index_prod]
    exact Nat.mul_le_mul r s
end Step

end QIso.Twins
