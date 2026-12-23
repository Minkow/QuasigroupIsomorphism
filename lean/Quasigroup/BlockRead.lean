import Quasigroup.BlockSystem

/-!
# Reading the kernel of the block action on a single block

All block restrictions see a given simple coordinate, or none does.
A surjective image of the subgroup fixing one block pointwise would
persist after intersecting the kernels for all blocks.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Subgroup Equiv Finset
namespace QIso.Overlap
open Diagonal
variable {G α β T : Type*} [Group G] {ρ : G →* Perm α} {R M : Subgroup G}

namespace Blocks
variable (P : Blocks ρ β) [Group T] [IsSimpleGroup T]

omit [IsSimpleGroup T] in
theorem transport_kernel (f : G →* T) (h : Transitive ρ R) (zero : R ≤ f.ker)
    {b : β} (full : (P.part b).ker.map (f.comp P.K.subtype) = ⊤) (c : β) :
    (P.part c).ker.map (f.comp P.K.subtype) = ⊤ := by
  obtain ⟨u,hu,rfl⟩ := P.transitive h b c
  apply top_unique
  intro t _
  obtain ⟨g,hg,he⟩ := mem_map.mp (show t ∈ (P.part b).ker.map (f.comp P.K.subtype) by
    rw [full]; trivial)
  obtain ⟨k,hk,fixed⟩ := P.conj_part hg u
  refine ⟨k,fixed,?_⟩
  change f k.val = t
  rw [hk,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp (zero hu),one_mul,inv_one,mul_one]
  exact he

theorem read [Finite β] (f : G →* T) (nonab : Nonabelian T)
    (h : Transitive ρ R) (zero : R ≤ f.ker) (acts : ρ.ker ≤ f.ker)
    (onto : Function.Surjective (f.comp P.K.subtype)) (b : β) :
    (P.part b).ker ≤ (f.comp P.K.subtype).ker := by
  by_contra bad
  let F := f.comp P.K.subtype
  have full : (P.part b).ker.map F = ⊤ :=
    ((inferInstance : (P.part b).ker.Normal).map F onto).eq_bot_or_eq_top.resolve_left
      (fun e => bad ((Subgroup.map_eq_bot_iff _).mp e))
  letI := Fintype.ofFinite β
  have hi := Diagonal.many univ F (fun c => (P.part c).ker) onto (fun _ => inferInstance)
    (perfect nonab) (fun c _ => P.transport_kernel f h zero full c)
  obtain ⟨t,ne⟩ := exists_ne (1 : T)
  obtain ⟨g,hg,hg'⟩ := mem_map.mp
    (show t ∈ (⨅ c ∈ univ, (P.part c).ker : Subgroup P.K).map F by rw [hi]; trivial)
  have trivial : g.val ∈ ρ.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Perm.ext
    intro x
    have h₁ : (⨅ c ∈ univ, (P.part c).ker : Subgroup P.K) ≤ (P.part (P.q x)).ker :=
      iInf₂_le _ (mem_univ _)
    exact (P.part_kernel (P.q x) g).mp (h₁ hg) _ rfl
  exact ne (hg'.symm.trans (MonoidHom.mem_ker.mp (acts trivial)))

theorem part_elementary {p : ℕ} (b : β) (e : ElementaryImage ρ M p) :
    ElementaryImage (P.part b) (M.subgroupOf P.K) p := by
  refine ⟨e.prime,?_,?_⟩
  · intro g hg k hk
    rw [← map_mul,← map_mul]
    apply Perm.ext
    intro x
    apply Subtype.ext
    rw [P.part_val,P.part_val,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,
      e.comm g.val hg k.val hk]
  · intro g hg
    rw [← map_pow]
    apply Perm.ext
    intro x
    apply Subtype.ext
    rw [P.part_val,Subgroup.coe_pow,map_pow,e.power g.val hg]
    rfl

end Blocks
end QIso.Overlap
