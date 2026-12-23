import Quasigroup.TableRun

/-! The old action includes arbitrary auxiliary coordinates.
It specifies the action on the old subtable and on the batch names.
A global reference comparison will identify the target labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

structure Base (V : Family P) (G : Type u) [Group G] where
  names : NameAction V G
  old : G →* Perm (Batch V.label V.zero)

namespace Base
variable (U : Base V G)

structure Compatible (g : G) (p : Perm α) : Prop where
  move : ∀ x, V.label (p x) = U.names.ρ g (V.label x)
  const : ∀ x : Batch V.label V.zero, p x.val = (U.old g x).val

theorem identity : U.Compatible 1 1 := by
  constructor <;> intro x <;> rw [map_one] <;> rfl

namespace Compatible
variable {U} {g h : G} {p q : Perm α}

theorem mul (hp : U.Compatible g p) (hq : U.Compatible h q) :
    U.Compatible (g*h) (p*q) := by
  constructor
  · intro x
    rw [Perm.mul_apply,hp.move,hq.move,map_mul,Perm.mul_apply]
  intro x
  rw [Perm.mul_apply,hq.const,hp.const,map_mul,Perm.mul_apply]

theorem inv (hp : U.Compatible g p) : U.Compatible g⁻¹ p⁻¹ := by
  constructor
  · intro x
    apply (U.names.ρ g).injective
    rw [← hp.move,Perm.apply_inv_self,map_inv,Perm.apply_inv_self]
  intro x
  apply p.injective
  rw [Perm.apply_inv_self,hp.const,map_inv,Perm.apply_inv_self]

theorem maps (hp : U.Compatible g p) (i : V.Names) :
    p '' V.row {i} = V.row {U.names.ρ g i} := by
  ext y
  obtain ⟨x,rfl⟩ := p.surjective y
  have eq : p x ∈ p '' V.row {i} ↔ x ∈ V.row {i} :=
    ⟨fun ⟨_,t,e⟩ => p.injective e ▸ t,Set.mem_image_of_mem _⟩
  rw [eq,in_scope,in_scope,mem_singleton,mem_singleton,hp.move,(U.names.ρ g).injective.eq_iff]
  refine or_congr ?_ Iff.rfl
  change x ∈ V.H.S ↔ p x ∈ V.H.S
  rw [← V.at_zero,← V.at_zero,hp.move]
  exact ⟨fun h => h.symm ▸ U.names.zero g,
    fun h => (U.names.ρ g).injective (h.trans (U.names.zero _).symm)⟩

end Compatible

def ambient : Subgroup (G × Perm α) where
  carrier := {z | U.Compatible z.1 z.2}
  one_mem' := U.identity
  mul_mem' := fun a b => Compatible.mul a b
  inv_mem' := fun a => Compatible.inv a

end Base
end QIso.Glue.Family
