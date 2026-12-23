import Quasigroup.CliffordCommutant

/-! The output of recognizing one retained row. Its multiplicity is an exact divisor, its field equals the additive centralizer, and the prime-field realization is simple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Clifford
open Submodule Module
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {R : Type w} [Ring R] [Module R V]

open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} [Fact p.Prime] {Q : Problem.{u,v,w} p}
  {m l c d : ℕ}

variable {N : Subgroup Q.Marginal}

namespace Realization
variable (T : Realization N) [N.Normal] (i : Q.Irreducible) (a : Primitive Q) (big : 9 ≤ T.rank)

structure Split (T : Realization N) where
  count : ℕ
  pos : 0 < count
  b : Q.X ≃ₗ[ZMod p] (Fin count → T.E.U)
  moves : ∀ g x j, b (action N g x) j = T.E.act g (b x j)
  dimension : Q.a = count * (T.degree * T.rank)
  simple : IsSimpleModule (algebra Q.Marginal.subtype N) T.E.inside
  field_exact : ∀ F : T.E.U →+ T.E.U, T.E.endo F → ∃! c : T.K, F = T.E.multiply c

include i a big in
theorem reading : Nonempty T.Split := by
  obtain ⟨n,b,t⟩ := T.copies i a big
  have eq : Q.a = n * (T.degree * T.rank) := by
    rw [T.volume]
    simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Fintype.card_fin] using b.finrank_eq
  have z : 0 < Q.a := Module.finrank_pos_iff.mpr T.E.inj.nontrivial
  have pos : 0 < n := by
    by_contra! h
    rw [eq,show n = 0 by omega,zero_mul] at z
    omega
  exact ⟨⟨n,pos,b,t,eq,T.E.simple i a (T.rank_one big),T.endomorphisms i a big⟩⟩

include i a big in
theorem commutative : Twins.commutative T.E.act := by
  intro f g u v
  obtain ⟨c,h,_⟩ := T.endomorphisms i a big f.toAddMonoidHom
    (fun g x => DFunLike.congr_fun (u g).eq x)
  obtain ⟨e,l,_⟩ := T.endomorphisms i a big g.toAddMonoidHom
    (fun f x => DFunLike.congr_fun (v f).eq x)
  apply AddEquiv.ext
  intro x
  change f.toAddMonoidHom (g.toAddMonoidHom x) = g.toAddMonoidHom (f.toAddMonoidHom x)
  rw [h,l]
  exact smul_comm c e x

end Realization

end QIso.Clifford

