import Quasigroup.CatalogTrials

/-! A block matrix can occur in many questions. To get its answer list, use one occurrence from the finite input and project that list. No inverse image search over moves is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe s t u v w i j a b c
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}
variable {Y : Type b} {X : Type a} {V : I → Type c}

variable (P : Pool J A B) (x : A → X) (y : B → Y)

def projectList : Pool J X Y where
  asks := P.asks.image x
  offer j u := match pick P.asks (fun a => x a = u) with
    | some a => (P.offer j a).image y
    | none => ∅

theorem project_count : (projectList P x y).asks.card ≤ P.asks.card := card_image_le

theorem projected {v : Ω → X → Y} (u : Good D eval k P)
    (h : ∀ e a, y (eval e a) = v e (x a)) :
    Good D v k (projectList P x y) := by
  intro j L m
  obtain ⟨a,o,rfl⟩ := mem_image.mp m
  obtain ⟨b,w,z⟩ := succeeds (P := fun b => x b = x a) o rfl
  have c := u j b (picked w).1
  simp only [projectList,w]
  exact ⟨card_image_le.trans c.1,fun e t =>
    mem_image.mpr ⟨_,c.2 e t,(h e b).trans (congrArg (v e) z)⟩⟩

end QIso.Catalog

