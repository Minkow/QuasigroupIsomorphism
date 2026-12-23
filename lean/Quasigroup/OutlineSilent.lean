import Quasigroup.CarryNewKernel
import Quasigroup.OutlineProfile

/-! Once the old points and new coordinates are fixed, the kernel embeds into a product of groups with k determining points apiece. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Outline
open Geometry Glue Finset Equiv
universe u v w t
variable {α β γ V W Y : Type u} [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
open Carry Factors
variable {A : Profile P V} {G : Type u} [Group G] {k n : ℕ}

variable (f : G →* Perm α)
  (inj : Function.Injective f)
  (iso : ∀ g, P.Iso P (f g))
  (fixed : ∀ g, ∀ x ∈ A.H.S, f g x = x)
  (names : ∀ g x, A.name (f g x) = A.name x)
  (small : ∀ x, Small P ↑A.H.S A.part.E (2^k*A.H.S.card) x)

def blocks : Blocks α f k where
  part := Glue.block A.part.E
  stable g x y := by
    change A.part.E x (f g y) ↔ A.part.E x y
    rw [← A.part.eq_name,← A.part.eq_name]
    exact iff_of_eq (congrArg (A.name x = ·) (names g y))
  roots x := by
    obtain ⟨R,_,m,s⟩ := P.few_roots _ A.H.present _ Set.subset_union_left (small x)
    refine ⟨R,s,fun g h same y i => ?_⟩
    let E := {z | f g z = f h z}
    have cl : P.Closed E := by
      intro a b v w
      change f g (P.mul a b) = f h (P.mul a b)
      rw [iso g,iso h]
      exact congrArg₂ P.mul v w
    have sub : ↑(A.H.S ∪ R) ⊆ E := by
      rw [coe_union]
      refine Set.union_subset (fun z t => ?_) (fun _ t => same t)
      exact (fixed g z t).trans (fixed h z t).symm
    exact P.gen_le cl sub (m (Or.inr i))
  full g h := inj (by
    rw [map_one]
    exact Equiv.ext fun x => h x x (A.part.E.refl x))

include fixed names small inj iso in
theorem cap (ambient : Fintype.card α ≤ n) :
    Cap G ((k:ℝ)*Real.logb 2 n) := by
  haveI : Nonempty α := ⟨A.H.present.choose⟩
  exact (blocks f inj iso fixed names small).ambient ambient

end QIso.Outline

