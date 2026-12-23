import Quasigroup.EnergySize

/-! Change variables inside a finite incidence count. Both the observation and the input labels may change. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} {B : Type v} {H : Type w} {J : Type t}

variable (e : A ≃ B) (S : Finset A) (T : Finset B)
def carries := ∀ x, e x ∈ T ↔ x ∈ S
variable {e S T}

theorem carries.whole (e : A ≃ B) [Fintype A] [Fintype B] : carries e univ univ :=
  fun _ => by simp

theorem carries.image (a : carries e S T) : S.image e = T := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [a x]
  simp

theorem carries.size (a : carries e S T) : num T = num S := by
  rw [← a.image,num,num,card_image_of_injective _ e.injective]

theorem carries.pair {d : H ≃ J} {U : Finset H} {V : Finset J}
    (a : carries e S T) (b : carries d U V) :
    carries (e.prodCongr d) (S ×ˢ U) (T ×ˢ V) := by
  rintro ⟨x,y⟩
  rw [Equiv.prodCongr_apply,mem_product,mem_product]
  exact and_congr (a x) (b y)

theorem carries.filter {P : A → Prop} {Q : B → Prop} [DecidablePred P] [DecidablePred Q]
    (a : carries e S T) (b : ∀ x, Q (e x) ↔ P x) :
    carries e (S.filter P) (T.filter Q) := by
  intro x
  rw [mem_filter,mem_filter,a x,b x]

theorem image_move (e : A ≃ B) (S : Finset A) : carries e S (S.image e) := by
  intro x
  simp

end QIso.Energy

