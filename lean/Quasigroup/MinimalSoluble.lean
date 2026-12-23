import Quasigroup.LinearInduction
import Quasigroup.LinearSection

/-! Minimality of the normal subgroup yields irreducibility of
the entire conjugation image. No separate action of a point
stabilizer needs to be constructed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble
open Equiv MulAction Subgroup Factors Overlap
universe u v

variable {G : Type u} [Group G]

structure Chief (N : Subgroup G) : Prop where
  nonzero : N ≠ ⊥
  least : ∀ K : Subgroup G, K.Normal → K ≤ N → K ≠ ⊥ → N ≤ K

theorem minimal_abelian (G : Type u) [Group G] [Finite G] [Nontrivial G] [IsSolvable G] :
    ∃ N : Subgroup G, ∃ p : ℕ, N.Normal ∧ Chief N ∧ Elementary N p := by
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective
  let T := {N : Subgroup G | N.Normal ∧ N ≠ ⊥}
  obtain ⟨N,⟨norm,nz⟩,minimal⟩ := (Set.toFinite T).exists_minimalFor id T
    ⟨⊤,inferInstance,top_ne_bot⟩
  have c : Chief N := ⟨nz,fun _ a b d => minimal ⟨a,d⟩ b⟩
  haveI : IsSolvable N := solvable_of_solvable_injective N.subtype_injective
  have ne (K : Subgroup G) : (¬ K ≤ (MonoidHom.id G).ker) ↔ K ≠ ⊥ := by simp
  obtain ⟨p,h⟩ := elementary_image ((ne N).mpr nz)
    (fun K a b d => c.least K a b ((ne K).mp d))
  exact ⟨N,p,norm,c,h.prime,fun a b => Subtype.ext (h.comm _ a.property _ b.property),
    fun a => Subtype.ext (h.power _ a.property)⟩

abbrev conjugate (N : Subgroup G) [N.Normal] : G →* MulAut N := MulAut.conjNormal

theorem invariant_normal {N : Subgroup G} [N.Normal] {A : Subgroup N}
    (h : Factors.Stable (conjugate N).range A) : (A.map N.subtype).Normal := by
  constructor
  rintro _ ⟨a,m,rfl⟩ g
  exact ⟨(conjugate N) g a,h ((conjugate N).rangeRestrict g) a m,rfl⟩

theorem Chief.irreducible {N : Subgroup G} [N.Normal] (h : Chief N) :
    Factors.Irreducible (conjugate N).range := by
  intro A keep
  by_cases zero : A = ⊥
  · exact .inl zero
  have nz : A.map N.subtype ≠ ⊥ := by
    intro e
    apply zero
    apply bot_unique
    apply map_subtype_le_map_subtype.mp
    rw [e]
    exact bot_le
  have a := h.least _ (invariant_normal keep) (map_subtype_le A) nz
  exact .inr (top_unique (map_subtype_le_map_subtype.mp ((map_subtype_le _).trans a)))

end QIso.Soluble
