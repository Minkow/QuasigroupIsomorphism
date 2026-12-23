import Supplement.DeletedDifferences

/-!
# Simplicity and invariant functionals of the augmentation module
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Deletion
open Module CyclicScan CyclicScan.Deleted Finset
universe u v w t
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
  {K : Type w} [Field K] [Module K V] {I : Type t} [Fintype I]
  {ρ : G →* AddAut V} {F : Aug K I →ₗ[K] V}

theorem simple (m : Model ρ F) (W : Submodule K V)
    (stable : ∀ g, ∀ x ∈ W, ρ g x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases z : W = ⊥
  · exact Or.inl z
  right
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  obtain ⟨y,rfl⟩ := m.onto x
  have n := mt (m.ker y).mpr nx
  push_neg at n
  obtain ⟨i,j,e⟩ := n
  have t : Invariant (W.comap F) := by
    intro σ ev a ha
    obtain ⟨g,h⟩ := m.even σ ev
    exact Submodule.mem_comap.mpr ((h a).symm ▸ stable g _ ha)
  have b := large_subspace m.letters t (x := y) hx e
  apply top_unique
  intro v _
  obtain ⟨w,rfl⟩ := m.onto v
  exact Submodule.mem_comap.mp (show w ∈ W.comap F by rw [b]; trivial)

theorem no_functional (n : 5 ≤ Fintype.card I) (f : Aug K I →ₗ[K] K)
    (h : ∀ σ : Equiv.Perm I, σ.sign = 1 → ∀ x, f (permute σ x) = f x) :
    ∀ x, f x = 0 := by
  have st : Invariant (LinearMap.ker f) := by
    intro σ ev x hx
    exact LinearMap.mem_ker.mpr ((h _ ev x).trans (LinearMap.mem_ker.mp hx))
  obtain ⟨i,j,k,ij,ki,kj⟩ := three n
  obtain ⟨l,li,lj,lk,_⟩ := spare n i j k k
  let σ := Deleted.round i k l
  have step : permute σ (diff K i j) = diff K k j := by
    rw [permute_diff]
    unfold σ
    rw [round_hit _ ki.symm li.symm,round_miss ij.symm kj.symm lj.symm]
  have u : diff K k i ∈ LinearMap.ker f := by
    have eq : diff K k i = permute σ (diff K i j) - diff K i j := by
      rw [step]
      apply Subtype.ext
      change (_ - _) = (_ - _) - (_ - _)
      abel
    rw [LinearMap.mem_ker,eq,map_sub,h σ (even_round ki.symm lk.symm),sub_self]
  have full := generate n st ki u
  exact fun x => LinearMap.mem_ker.mp (show x ∈ LinearMap.ker f by rw [full]; trivial)

def dot (x y : Aug K I) := ∑ i, x.val i * y.val i

theorem radical (x : Aug K I) : (∀ y, dot x y = 0) ↔ ∀ i j, x.val i = x.val j := by
  constructor
  · intro h i j
    have e := h (diff K i j)
    simp only [dot,diff,Pi.sub_apply,mul_sub,sum_sub_distrib] at e
    simpa [Pi.single_apply,sub_eq_zero] using e
  intro h y
  by_cases t : Nonempty I
  · obtain ⟨i⟩ := t
    have c (j) := h j i
    have u : ∑ j, y.val j = 0 := LinearMap.mem_ker.mp y.property
    exact (sum_congr rfl (fun j _ => congrArg (· * y.val j) (c j))).trans
      (by rw [←mul_sum,u,mul_zero])
  letI := not_nonempty_iff.mp t
  simp [dot]

theorem alternating (x : Aug (ZMod 2) I) : dot x x = 0 := by
  have pair (a : ZMod 2) : a*a = a := by
    simpa only [sq,ZMod.card] using FiniteField.pow_card a
  simp only [dot,pair]
  exact LinearMap.mem_ker.mp x.property

end QIso.Supplement.Deletion
