import Quasigroup.IsolationJoint

/-! Full projections onto the entire retained product follow from local surjections with representation gaps. No simplicity or solubility hypothesis is necessary for this implication. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}
variable {I : Type v} {C : I → Type u} [∀ i, Group (C i)]
    (B : ∀ i, Projection G (C i)) {r : I → ℕ} {i j : I}
variable [Finite G] {B}

structure Independent (B : ∀ i, Projection G (C i)) (r : I → ℕ) (a : ℕ) : Prop where
  distinct : ∀ i j, i ≠ j → Nat.Coprime (r i) (r j)
  see : ∀ i, (B i).Visible (r i) a
  target : ∀ i, Target (C i) (r i) a

namespace Independent
variable (t : Independent B r a)
include t

theorem isolated (i : I) : (away B i).map (B i).read = ⊤ := by
  obtain ⟨H,e,_,h⟩ := (t.target i).lift (B i).read_sur
  have sub : H ≤ away B i := by
    intro x hx
    exact (away_iff B).mpr fun j ne =>
      (t.see j).silent (t.distinct i j ne) h (B i).domain.subtype hx
  exact top_unique (e.symm.le.trans (map_mono sub))

theorem axis (i : I) (w : C i) : Pi.mulSingle i w ∈ (combined B).range := by
  obtain ⟨x,m,e⟩ := mem_map.mp (show w ∈ (away B i).map (B i).read by
    rw [t.isolated i]; trivial)
  refine ⟨⟨x,away_mem B m⟩,?_⟩
  funext j
  by_cases ij : i = j
  · subst j
    rw [Pi.mulSingle_eq_same]
    exact e
  rw [Pi.mulSingle_eq_of_ne (Ne.symm ij)]
  exact (B j).read_one (x := ⟨x,inside B j (away_mem B m)⟩)
    ((away_iff B).mp m j ij)

theorem onto [Finite I] : Function.Surjective (combined B) := by
  apply MonoidHom.range_eq_top.mp
  apply eq_top_iff.mpr
  rw [←Subgroup.pi_top]
  apply pi_le_iff.mpr
  intro i
  rintro _ ⟨w,_,rfl⟩
  exact t.axis i w

end Independent

end QIso.Isolation

