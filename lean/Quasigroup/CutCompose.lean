import Quasigroup.CutSection

/-! The preimage of the final quotient is taken only once. Its kernel embeds modulo the previous kernel into the next soluble kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {A : Type w} [Group A] {B : Type z} [Group B]

theorem extend_kernel (f : G →* W) (g : W →* A) (a : IsSolvable f.ker)
    (b : IsSolvable g.ker) : IsSolvable (g.comp f).ker := by
  let N := (g.comp f).ker
  have u : f.ker ≤ N := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    change g (f x) = 1
    rw [hx,map_one]
  let t := (f.comp N.subtype).codRestrict g.ker (fun x => x.property)
  apply solvable_of_ker_le_range (Subgroup.inclusion u) t
  intro x hx
  have r : x.val ∈ f.ker := congrArg (fun z : g.ker => z.val) (MonoidHom.mem_ker.mp hx)
  exact ⟨⟨x.val,r⟩,rfl⟩

namespace Section
variable (P : Section G W) (Q : Section W A)

theorem small_down : IsSolvable (P.down Q).ker := by
  haveI := P.small
  let N := (P.down Q).ker
  let v := (inclusion (P.below Q)).comp N.subtype
  have z (x : N) : v x ∈ P.map.ker :=
    congrArg (fun a : Q.domain => a.val) (MonoidHom.mem_ker.mp x.property)
  apply solvable_of_solvable_injective (f := v.codRestrict P.map.ker z)
  intro x y h
  apply Subtype.ext
  apply inclusion_injective (P.below Q)
  exact congrArg (fun a : P.map.ker => a.val) h

def thenCut : Section G A where
  domain := P.meet Q
  map := Q.map.comp (P.down Q)
  onto := Q.onto.comp (P.sur Q)
  small := extend_kernel _ _ (P.small_down Q) Q.small

theorem multiply : (P.thenCut Q).domain.index = P.domain.index * Q.domain.index :=
  (P.charge Q).trans (Nat.mul_comm _ _)

end Section

end QIso.Cut

