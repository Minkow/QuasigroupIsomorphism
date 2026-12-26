import Supplement.Alternating.Differences

/-!
# The augmentation map

The choice of a base letter contributes a constant term. The
augmentation condition cancels that term, even when the characteristic
divides the number of letters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Alternating.Differences
open Deletion Finset Module
universe v
variable {G I D V : Type v} [Group G] [Fintype I] [Field D] [AddCommGroup V]
  [Module D V] {σ : G →* Equiv.Perm I} {ρ : G →* AddAut V}
  {u : I → I → V}

def linear (D : Type v) [Field D] [Module D V] (u : I → I → V) (o : I) : Aug D I →ₗ[D] V where
  toFun x := ∑ i, x.val i • u o i
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,smul_smul]

variable (f : Differences σ ρ u)

include f in
theorem difference (D : Type v) [Field D] [Module D V] (o i j : I) :
    linear D u o (diff D j i) = u i j := by
  change (∑ l, ((Pi.single j 1 : I → D) l - (Pi.single i 1 : I → D) l) • u o l) = _
  simp only [sub_smul,Finset.sum_sub_distrib,Pi.single_apply,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',mem_univ,if_true]
  exact sub_eq_of_eq_add' (f.sum o i j).symm

variable (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)

include f lin in
theorem permuted (o : I) (g : G) (x : Aug D I) :
    linear D u o (permute (σ g) x) = ρ g (linear D u o x) := by
  change (∑ i, (permute (σ g) x).val i • u o i) = ρ g (∑ i, x.val i • u o i)
  rw [←Equiv.sum_comp (σ g) (fun i => (permute (σ g) x).val i • u o i)]
  have t (i : I) : u o (σ g i) = u o (σ g o) + ρ g (u o i) := by
    rw [←f.equivariant,f.sum]
  have z : ∑ i, x.val i = 0 := LinearMap.mem_ker.mp x.property
  trans ∑ i, x.val i • (u o (σ g o) + ρ g (u o i))
  · apply Finset.sum_congr rfl
    intro i _
    rw [permute_apply,t]
  simp only [smul_add,Finset.sum_add_distrib,←Finset.sum_smul,z,
    zero_smul,zero_add,map_sum,lin]

include f lin in
theorem section_of_differences (d : Dense ρ D) (c : Cover σ) :
    ∃ π : Aug D I →ₗ[D] V, Deletion.Section ρ σ (Aug D I) π := by
  obtain ⟨i,j,n⟩ := f.nonzero
  let F := linear D u i
  have st (g : G) (v : V) (m : v ∈ (LinearMap.range F).toAddSubgroup) :
      ρ g v ∈ (LinearMap.range F).toAddSubgroup := by
    obtain ⟨x,rfl⟩ := m
    exact ⟨_,f.permuted lin i g x⟩
  have nz : F (diff D j i) ≠ 0 := by unfold F; rw [f.difference]; exact n
  exact ⟨F,c.onto.ge,d.spans _ st ⟨_,rfl⟩ nz,fun g x =>
    ⟨permute _ x,fun _ => rfl,f.permuted lin i g x⟩⟩

end QIso.Supplement.Alternating.Differences
