import Quasigroup.NameRoundsParameters
import Quasigroup.NameRoundsFamily

/-! Propagate every solution through the zero layer and the successor layer. The action used at a successor comes entirely from the preceding prefix. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameRounds
open Equiv Short Schreier Glue Geometry Outline NameLift
universe u v w t
variable {α β V W : Type u} [Fintype α] [Fintype β] {P : Table α} {Q : Table β}
  {A : Profile P V} {B : Profile Q W} {j n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 260000
variable [Add V] [Add W] (A : Profile P V) (B : Profile Q W) (t : V ≃+ W)

variable (r : Range (AddAut V))

theorem seed [Fintype V] [Fintype W] (all : ∀ g, r.has g) :
    (start t r).Extends (first A) (first B) (compatible A B t) (pair A B t 0) := by
  refine ⟨fun g _ => all g,?_,?_⟩
  · rintro g p ⟨d,m⟩
    exact preserves d _ _ _ (fun _ _ h => start_move m h)
  rintro g p _ _ _ ⟨d,m,x,y,h,rfl,rfl⟩
  exact start_move m h

variable {r} (u : Pass (compatible A B t) (pair A B t j) n r)

theorem follows {x : AddAut V} (p : r.has x) {d : A.Names ≃ B.Names}
    (m : Match A B d (cross t x)) : Follows d (u.way.map x p) :=
  fun a b e => u.carries x p ⟨d,m⟩ _ _ ⟨d,m,a,b,e,rfl,rfl⟩

theorem next :
    (expand A B u.way).Extends (later A j) (later B j)
      (compatible A B t) (pair A B t (j+1)) := by
  refine ⟨u.stays,?_,?_⟩
  · rintro g p ⟨d,m⟩
    exact preserves d _ _ _ (fun _ _ h => later_move m (follows A B t u p m) h)
  rintro g p _ _ _ ⟨d,m,x,y,h,rfl,rfl⟩
  exact later_move m (follows A B t u p m) h

end QIso.NameRounds

