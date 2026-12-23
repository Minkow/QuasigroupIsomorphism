import Quasigroup.SpecialSimple

/-! Two faithful-in-aggregate rows on the same perfect group. Their central preimages coincide, even if only the second row forgets the center. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup Moving Separation
universe u
variable {G : Type u} [Group G]

def RowGroup (G : Type u) [Group G] : Bool → Type u
  | false => G
  | true => G ⧸ center G

instance instRowGroup (G : Type u) [Group G] : ∀ b, Group (RowGroup G b)
  | false => inferInstanceAs (Group G)
  | true => inferInstanceAs (Group (G ⧸ center G))

def pair (G : Type u) [Group G] : ∀ b, G →* RowGroup G b
  | false => MonoidHom.id G
  | true => QuotientGroup.mk' (center G)

theorem faith (x y : G) (same : ∀ i, pair G i x = pair G i y) : x = y :=
  same false

theorem onto (G : Type u) [Group G] : ∀ i, Function.Surjective (pair G i)
  | false => Function.surjective_id
  | true => QuotientGroup.mk'_surjective _

theorem both_quasi (q : Quasi G) : ∀ i, Quasi (RowGroup G i)
  | false => q
  | true => (shadow q).2

theorem keys (q : Quasi G) : ∀ i, Cut.scalar (pair G) i = center G
  | false => rfl
  | true => by
    change (center (G ⧸ center G)).comap (QuotientGroup.mk' (center G)) = _
    rw [(shadow q).1]
    exact QuotientGroup.ker_mk' _

theorem representatives (q : Quasi G) : Cut.Choice (pair G) {true} := by
  refine ⟨fun i _ => ?_,?_,fun i _ => ⟨true,by simp,(keys q _).trans (keys q _).symm⟩⟩
  · rw [keys q]
    intro e
    letI := q.simple
    have t : Function.Surjective (QuotientGroup.mk' (center G)) := QuotientGroup.mk'_surjective _
    obtain ⟨a,ne⟩ := exists_ne (1 : G ⧸ center G)
    obtain ⟨x,rfl⟩ := t a
    exact ne ((QuotientGroup.eq_one_iff x).mpr (e.symm ▸ mem_top x))
  simp

end QIso.Special

