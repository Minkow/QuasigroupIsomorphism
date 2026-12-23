import Quasigroup.MillerShort

/-! Every successful recursive call returns an automorphism subgroup of the whole input. This bounds the stored list length by a quadratic in the logarithm of the order. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Order
variable (d : Order α) (P Q : Table α) (nextStep : Partial α → Report α)
  (s : Partial α)

variable [Nonempty α] {r : Perm α} {L : List (Perm α)}

theorem output (room : Fintype.card α ≤ s.keys.card+k)
    (ok : (d.search P Q k s).state = some (r,L))
    (u : Fintype.card α ≤ 2^b) :
    P.Iso Q r ∧ groupOf L ≤ P.aut ∧ L.length ≤ b*(b+1) := by
  have h := d.correct P Q s k room
  unfold Partial.Exact at h
  rw [ok] at h
  have z := (Records.matches_iff (s.goal P Q) _).mpr h
  have a : P.Iso Q r := z.1.1
  have c : groupOf L ≤ P.aut := by
    intro g i
    have v := ((Stack.target P Q).cosets r a (r*g)).mp
      (show P.Iso Q (r*g) from
        ((h _).mpr (mem_coset.mpr ⟨g,i,rfl⟩)).1)
    change r⁻¹ * (r*g) ∈ P.aut at v
    rwa [inv_mul_cancel_left] at v
  refine ⟨a,c,?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((d.small P Q s k _ _ ok).trans (P.size_of_subgroup u _ (fun _ h => c h)))

theorem answer (ok : (d.solve P Q).state = some (r,L)) :
    P.Iso Q r ∧ groupOf L = P.aut ∧
    (∀ e, P.Iso Q e ↔ e ∈ coset r (groupOf L)) ∧
    L.length ≤ ((Fintype.card α).log2+1)*((Fintype.card α).log2+2) := by
  have h := d.exact_solve P Q
  rw [ok] at h
  have e : groupOf L = P.aut := h.2
  refine ⟨h.1,e,?_,(d.output P Q (Partial.empty α) (by omega) ok Nat.lt_log2_self.le).2.2⟩
  intro f
  rw [e,P.iso_coset Q h.1,mem_coset]
  rfl

end Order

end QIso.Miller

