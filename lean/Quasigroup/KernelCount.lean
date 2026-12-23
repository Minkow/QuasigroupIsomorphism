import Quasigroup.KernelScan
import Quasigroup.PositionTour

/-! All orbit blocks have the same order. Their number bounds an
orbit search by the bit dimension without listing the acting group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Cross Tensor
universe u v w z
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {I : Type w} {H : Subgroup G} {ρ : Rep G M} {N : ℕ}

local notation "End" => AddMonoid.End
variable {D : Subring (End M)} {U V : AddSubgroup M} {f : End M}

variable [Finite M]

def blockEquiv (ρ : Rep G M) (U : AddSubgroup M) (g : G) :
    U ≃+ move ρ g U where
  toFun x := ⟨act ρ g x.val,moved ρ g x.property⟩
  invFun y := ⟨act ρ g⁻¹ y.val,(in_move ρ g _).mp y.property⟩
  left_inv x := Subtype.ext (undo ρ g x.val)
  right_inv y := Subtype.ext (act_cancel ρ g y.val)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

omit [Finite M] in
theorem block_order (i : Family ρ U) : Nat.card (Family.slot i) = Nat.card U := by
  obtain ⟨g,rfl⟩ := Family.reach i
  exact Nat.card_congr (blockEquiv ρ U g).symm.toEquiv

theorem count (ρ : Rep G M) (U : AddSubgroup M) :
    Nat.card (∀ i : Family ρ U, Family.slot i) =
      Nat.card U ^ Fintype.card (Family ρ U) := by
  rw [Nat.card_pi]
  simp only [block_order,Finset.prod_const,Finset.card_univ]

theorem OrbitSum.card (h : OrbitSum ρ U) :
    Nat.card U ^ Fintype.card (Family ρ U) = Nat.card M :=
  (count ρ U).symm.trans (Nat.card_congr (Equiv.ofBijective _ h.bijective))

theorem OrbitSum.many (h : OrbitSum ρ U) : 1 < Fintype.card (Family ρ U) := by
  by_contra! a
  have eq := h.card
  rw [le_antisymm a Fintype.card_pos,pow_one] at eq
  exact h.proper (AddSubgroup.eq_of_le_of_card_ge le_top (by rw [AddSubgroup.card_top,eq]))

theorem block_limit (ne : U ≠ ⊥) (inj : Function.Injective (assemble ρ U))
    (size : Nat.card M ≤ 2^N) : Fintype.card (Family ρ U) ≤ N := by
  haveI := U.nontrivial_iff_ne_bot.mpr ne
  have h := Nat.card_le_card_of_injective _ inj
  rw [count] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.pow_le_pow_left (show 2 ≤ Nat.card U from Finite.one_lt_card) _).trans (h.trans size))

theorem orbit_search (a : Atom D U) (comm : Commutative D) (ok : Normalizes ρ D)
    (S : List G) (gen : Short.groupOf S = ⊤) (size : Nat.card M ≤ 2^N) :
    let i := Family.first ρ U
    (Schreier.tour (Position.fixes i) S N).length ≤ N ∧
      ∀ j : Family ρ U, ∃ t ∈ Schreier.tour (Position.fixes i) S N, t • i = j := by
  intro i
  have h := block_limit a.pos
    (total_injective comm (Family.good a ok) Subtype.val_injective) size
  have lim : Schreier.Small (Short.groupOf S) (stabilizes i) N :=
    fun L sub sep => (Position.small S i L sub sep).trans h
  obtain ⟨fr,done⟩ := Schreier.closed (Position.fixes_ok i) lim
  refine ⟨lim _ fr.inside fr.unique,?_⟩
  intro j
  obtain ⟨g,rfl⟩ := Family.reach j
  obtain ⟨t,m,w⟩ := Schreier.factor (Position.fixes_ok i) fr done
    (show g ∈ Short.groupOf S by rw [gen]; trivial)
  have b : (t⁻¹*g) • i = i := Schreier.raw_le (Position.fixes_ok i) done w
  rw [mul_smul,inv_smul_eq_iff] at b
  exact ⟨t,m,b.symm⟩

end QIso.Soluble.Linear
