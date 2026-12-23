import Quasigroup.Nonabelian

/-! A simple nonabelian quotient of a finite product of simple
groups is supported at exactly one coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Diagonal
open Subgroup Finset Equiv
universe u v w
variable {I : Type u} {T : I → Type v} [∀ i, Group (T i)]
    {S : Type w} [Group S] [IsSimpleGroup S]

theorem eval_surj (T : I → Type v) [∀ i, Group (T i)] (i : I) :
    Function.Surjective (Pi.evalMonoidHom T i) :=
  fun t => ⟨Pi.mulSingle i t, Pi.mulSingle_eq_same i t⟩

variable [Fintype I] [∀ i, IsSimpleGroup (T i)]

theorem simple_source (f : (∀ i, T i) →* S) (onto : Function.Surjective f)
    (nonab : Nonabelian S) :
    ∃ j : I, ∀ x : ∀ i, T i, f x = 1 ↔ x j = 1 := by
  let K := fun i => (Pi.evalMonoidHom T i).ker
  suffices ∃ j, K j ≤ f.ker by
    obtain ⟨j,hj⟩ := this
    have e := equal_kernels _ _ (eval_surj T j) onto hj
    exact ⟨j,fun x => by rw [← MonoidHom.mem_ker,← e]; rfl⟩
  by_contra! miss
  have full : ∀ i ∈ univ, (K i).map f = ⊤ := by
    intro i _
    have norm : (K i).Normal := inferInstance
    exact (norm.map f onto).eq_bot_or_eq_top.resolve_left
      (fun h => miss i ((Subgroup.map_eq_bot_iff _).mp h))
  have whole := many univ f K onto (fun i => inferInstance) (perfect nonab) full
  obtain ⟨y,hy⟩ := exists_ne (1 : S)
  obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp (show y ∈ (⨅ i ∈ univ, K i : Subgroup _).map f
    from by rw [whole]; trivial)
  have id : x = 1 := funext fun i =>
    (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) (mem_univ _))
  exact hy (id ▸ map_one f)

omit [Fintype I] in
theorem identify_source {i j : I} (same : ∀ x : ∀ k, T k, x i = 1 ↔ x j = 1) : i = j := by
  by_contra ne
  obtain ⟨a,ha⟩ := exists_ne (1 : T j)
  have h := (same (Pi.mulSingle j a)).mp (Pi.mulSingle_eq_of_ne ne a)
  exact ha ((Pi.mulSingle_eq_same j a).symm.trans h)

end QIso.Diagonal
