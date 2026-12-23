import Quasigroup.IsolationOnto

/-! Every perfect subgroup of the restricted projection occurs on its own coordinate. Normality is proved after projection. No normality of a minimal lift is asserted. -/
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

def single (i : I) := (away B i).map (B i).localMap

instance normal_single (i : I) : (single (B := B) i).Normal :=
  (normal_away B i).map (B i).localMap (B i).local_sur

def views (B : ∀ i, Projection G (C i)) : joint B →* ∀ i, (B i).cut where
  toFun x i := extract B i x
  map_one' := funext fun i => (extract B i).map_one
  map_mul' x y := funext fun i => (extract B i).map_mul x y

omit [Finite G] in
theorem single_axis {w : (B i).cut} (m : w ∈ single (B := B) i) :
    Pi.mulSingle i w ∈ (views B).range := by
  obtain ⟨x,u,rfl⟩ := m
  refine ⟨⟨x,away_mem B u⟩,?_⟩
  funext j
  by_cases h : i = j
  · subst j
    rw [Pi.mulSingle_eq_same]
    rfl
  rw [Pi.mulSingle_eq_of_ne (Ne.symm h)]
  exact Subtype.ext ((away_iff B).mp u j h)

namespace Independent
variable (t : Independent B r a)
include t

theorem local_full (i : I) : (single (B := B) i).map (B i).q = ⊤ := by
  rw [single,map_map]
  exact t.isolated i

theorem survives (i : I) (small : IsSolvable (B i).q.ker) {H : Subgroup (B i).cut}
    (pf : Perfect H) : H ≤ single (B := B) i :=
  under (Separation.soluble (B i).q _ (t.local_full i)) pf

theorem simultaneous [Finite I] (small : ∀ i, IsSolvable (B i).q.ker)
    (H : ∀ i, Subgroup (B i).cut) (pf : ∀ i, Perfect (H i)) :
    Subgroup.pi Set.univ H ≤ (views B).range := by
  apply pi_le_iff.mpr
  intro i
  rintro _ ⟨x,m,rfl⟩
  exact single_axis (t.survives i (small i) (pf i) m)

end Independent

end QIso.Isolation

