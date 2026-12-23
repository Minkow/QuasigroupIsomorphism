import Quasigroup.IsolationProjection

/-! Intersect the local cuts just once. The index charge concerns the original projections and does not depend on any lifting subgroup. -/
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

def joint := ⨅ i, (B i).domain

theorem inside (i : I) : joint B ≤ (B i).domain := iInf_le _ i

def extract (i : I) : joint B →* (B i).cut :=
  (B i).localMap.comp (Subgroup.inclusion (inside B i))

def combined : joint B →* ∀ i, C i where
  toFun x i := (B i).q (extract B i x)
  map_one' := funext fun i => by rw [map_one,map_one]; rfl
  map_mul' x y := funext fun i => by rw [map_mul,map_mul]; rfl

theorem extract_apply (x : joint B) (i : I) :
    (extract B i x).val = (B i).view x := rfl

theorem combined_apply (x : joint B) (i : I) :
    combined B x i = (B i).q (extract B i x) := rfl

theorem index [Fintype I] : (joint B).index ≤ ∏ i, (B i).cut.index := by
  simpa only [Projection.cost] using index_iInf_le (fun i => (B i).domain)

def original := ⨅ i, (B i).view.ker

theorem original_le : original B ≤ joint B :=
  iInf_mono (fun i => (B i).included)

def away (i : I) : Subgroup (B i).domain :=
  ⨅ j, ⨅ _ : i ≠ j, ((B j).view.comp (B i).domain.subtype).ker

instance normal_away (i : I) : (away B i).Normal := by
  unfold away
  exact normal_iInf_normal (fun _ => normal_iInf_normal (fun _ => inferInstance))

theorem away_iff {x : (B i).domain} :
    x ∈ away B i ↔ ∀ j, i ≠ j → (B j).view x = 1 := by
  simp only [away,Subgroup.mem_iInf,MonoidHom.mem_ker,MonoidHom.comp_apply,
    Subgroup.coe_subtype]

theorem away_mem {x : (B i).domain} (m : x ∈ away B i) : x.val ∈ joint B := by
  apply mem_iInf.mpr
  intro j
  by_cases t : i = j
  · subst j
    exact x.property
  exact (B j).included ((away_iff B).mp m j t)

end QIso.Isolation

