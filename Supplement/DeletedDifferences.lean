import Supplement.DeletedKernel

/-!
# Coordinate differences generate the augmentation space

The two spare letters are selected outside the support of the first
difference. No transitivity theorem about alternating groups is required.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module CyclicScan CyclicScan.Deleted Finset
universe w t
variable {K : Type w} [Field K] {I : Type t} [Fintype I]
  {i j k : I} {W : Submodule K (Aug K I)}

theorem spare (n : 5 ≤ Fintype.card I) (i j k l : I) :
    ∃ m, m ≠ i ∧ m ≠ j ∧ m ≠ k ∧ m ≠ l := by
  have b : ({i,j,k,l} : Finset I).card < Fintype.card I := by
    have := card_insert_le i ({j,k,l} : Finset I)
    have := card_insert_le j ({k,l} : Finset I)
    have h := card_insert_le k ({l} : Finset I)
    rw [card_singleton] at h
    omega
  simpa only [mem_insert,mem_singleton,not_or] using outside _ b

theorem even_round (a : i ≠ j) (b : j ≠ k) : (round i j k).sign = 1 := by
  rw [Deleted.round,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap a,Equiv.Perm.sign_swap b]
  decide

theorem permute_diff (σ : Equiv.Perm I) (i j : I) :
    permute σ (diff K i j) = diff K (σ i) (σ j) := by
  apply Subtype.ext
  funext x
  obtain ⟨z,rfl⟩ := σ.surjective x
  rw [permute_apply]
  simp [diff,Pi.single_apply]

theorem expansion (j : I) (x : Aug K I) : ∑ i, x.val i • diff K i j = x := by
  apply Subtype.ext
  change (Aug K I).subtype (∑ i, x.val i • diff K i j) = x.val
  rw [map_sum]
  have t : ∑ i, x.val i = 0 := LinearMap.mem_ker.mp x.property
  have eq (i : I) : (Aug K I).subtype (x.val i • diff K i j) =
      Pi.single i (x.val i) - x.val i • Pi.single j (1 : K) := by
    rw [map_smul]
    change x.val i • ((Pi.single i (1 : K) - Pi.single j (1 : K)) : I → K) = _
    rw [smul_sub]
    congr 1
    funext z
    by_cases h : z = i <;> simp [Pi.single_apply,h]
  simp only [eq,sum_sub_distrib,univ_sum_single,←Finset.sum_smul,t,zero_smul,sub_zero]

def Invariant (W : Submodule K (Aug K I)) : Prop :=
  ∀ σ : Equiv.Perm I, σ.sign = 1 → ∀ x ∈ W, permute σ x ∈ W

theorem generate (n : 5 ≤ Fintype.card I) (h : Invariant W)
    (a : i ≠ j) (m : diff K i j ∈ W) : W = ⊤ := by
  have each (k : I) : diff K k j ∈ W := by
    by_cases ki : k = i
    · exact ki.symm ▸ m
    by_cases kj : k = j
    · rw [kj,show diff K j j = 0 by exact Subtype.ext (sub_self _)]
      exact W.zero_mem
    obtain ⟨l,li,lj,lk,_⟩ := spare n i j k k
    have e := h _ (even_round (Ne.symm ki) lk.symm) _ m
    rw [permute_diff,round_hit _ (Ne.symm ki) li.symm,round_miss a.symm (Ne.symm kj) lj.symm] at e
    exact e
  apply top_unique
  intro x _
  rw [←expansion j x]
  exact W.sum_mem (fun k _ => W.smul_mem _ (each k))

theorem isolate (x : Aug K I) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (u : x.val j = 0) (v : x.val k = 0) :
    permute (round i j k) x - x = x.val i • diff K j i := by
  apply Subtype.ext
  funext z
  obtain ⟨z,rfl⟩ := (round i j k).surjective z
  change (permute (round i j k) x).val _ - x.val _ = x.val i * (diff K j i).val _
  rw [permute_apply]
  by_cases zi : z = i
  · rw [zi,round_hit _ a b,diff_hit a.symm,u,sub_zero,mul_one]
  by_cases zj : z = j
  · have e : round i j k j = k := by
      rw [Deleted.round,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne b.symm c.symm]
    rw [zj,e,u,v,diff_miss c.symm b.symm,sub_zero,mul_zero]
  by_cases zk : z = k
  · have e : round i j k k = i := by
      rw [Deleted.round,Equiv.Perm.mul_apply,Equiv.swap_apply_right,Equiv.swap_apply_right]
    rw [zk,e,v]
    simp [diff,a]
  rw [round_miss zi zj zk,diff_miss zj zi,sub_self,mul_zero]

theorem large_subspace (n : 5 ≤ Fintype.card I) (h : Invariant W)
    {x : Aug K I} (hx : x ∈ W) (e : x.val i ≠ x.val j) : W = ⊤ := by
  have a : i ≠ j := fun r => e (congrArg x.val r)
  obtain ⟨k,ki,kj,_,_⟩ := spare n i j i j
  obtain ⟨l,li,lj,lk,_⟩ := spare n i j k k
  obtain ⟨m,mi,mj,mk,ml⟩ := spare n i j k l
  let σ := Deleted.round i j k
  let y := permute σ x - x
  have hy : y ∈ W := W.sub_mem (h σ (even_round a kj.symm) x hx) hx
  have ny : y.val j ≠ 0 := by
    have z := permute_apply σ x i
    rw [show σ i = j from round_hit i a ki.symm] at z
    exact sub_ne_zero.mpr (z.symm ▸ e : (permute σ x).val j ≠ x.val j)
  have away (t : I) (ti : t ≠ i) (tj : t ≠ j) (tk : t ≠ k) : y.val t = 0 := by
    have z := permute_apply σ x t
    rw [show σ t = t from round_miss ti tj tk] at z
    exact sub_eq_zero.mpr z
  have v := W.sub_mem (h _ (even_round lj.symm ml.symm) _ hy) hy
  rw [isolate y lj.symm mj.symm ml.symm (away l li lj lk) (away m mi mj mk)] at v
  apply generate n h lj
  simpa only [inv_smul_smul₀ ny] using W.smul_mem (y.val j)⁻¹ v

end QIso.Supplement.Deletion
