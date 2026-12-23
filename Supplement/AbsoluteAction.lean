import Supplement.ScalarChart
import Supplement.PrimeDual

/-!
# Absolute irreducibility and descent of invariant subspaces

The finite density argument supplies every coordinate map. After extension
these operators carry any nonzero coordinate of a vector to any chosen
basis direction.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Finset
universe u v w

def IrreducibleOver {G : Type u} [Group G] {V : Type v} [AddCommGroup V]
    (K : Type v) [Field K] [Module K V] (ρ : G →* AddAut V) : Prop :=
  ∀ U : Submodule K V, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → U = ⊥ ∨ U = ⊤

namespace ScalarChart
variable {G : Type u} [Group G] {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {C Z : Type w} [Field C] [Algebra K C] [AddCommGroup Z] [Module C Z]
  (A : ScalarChart K V C Z)
  {ρ : G →* AddAut V} {α : G →* (Z ≃ₗ[C] Z)}

def Extends (A : ScalarChart K V C Z) (ρ : G →* AddAut V) (α : G →* (Z ≃ₗ[C] Z)) : Prop :=
  ∀ g x, α g (A.incl x) = A.incl (ρ g x)

theorem transfer_operator (e : A.Extends ρ α) (H : Submodule C Z)
    (st : ∀ g, ∀ z ∈ H, α g z ∈ H)
    {f : AddMonoid.End V} (h : f ∈ operatorRing ρ) :
    ∃ t : End C Z, (∀ x, t (A.incl x) = A.incl (f x)) ∧ ∀ z ∈ H, t z ∈ H := by
  induction h using Subring.closure_induction with
  | mem r m =>
    obtain ⟨g,rfl⟩ := m
    exact ⟨(α g).toLinearMap,e g,st g⟩
  | zero => exact ⟨0,fun _ => (map_zero A.incl).symm,fun _ _ => H.zero_mem⟩
  | one => exact ⟨1,fun _ => rfl,fun _ => id⟩
  | add r s _ _ u v =>
    obtain ⟨a,ha,h⟩ := u
    obtain ⟨b,hb,k⟩ := v
    exact ⟨a+b,fun x => (congrArg₂ (· + ·) (ha x) (hb x)).trans
      (map_add A.incl _ _).symm,fun z m => H.add_mem (h z m) (k z m)⟩
  | neg r _ u =>
    obtain ⟨a,ha,h⟩ := u
    exact ⟨-a,fun x => (congrArg Neg.neg (ha x)).trans (map_neg A.incl _).symm,
      fun z m => H.neg_mem (h z m)⟩
  | mul r s _ _ u v =>
    obtain ⟨a,ha,h⟩ := u
    obtain ⟨b,hb,k⟩ := v
    exact ⟨a*b,fun x => (congrArg a (hb x)).trans (ha _),fun z m => h _ (k z m)⟩

theorem absolute (e : A.Extends ρ α) (d : Dense ρ K) : IrreducibleOver C (additive α) := by
  intro H st
  by_cases b : H = ⊥
  · exact Or.inl b
  right
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  obtain ⟨i,hi⟩ : ∃ i, A.ext z i ≠ 0 := by
    by_contra! t
    exact nz (A.ext.injective ((funext t).trans (map_zero A.ext).symm))
  have hit (x : V) : A.incl x ∈ H := by
    let f := (LinearMap.toSpanSingleton K V x).comp
      ((LinearMap.proj i).comp A.base.toLinearMap)
    obtain ⟨t,ht,r⟩ := A.transfer_operator e H st (d f)
    have onUnit (j : Fin A.n) :
        t (A.incl (A.unit j)) = if i = j then A.incl x else 0 := by
      rw [ht]
      change A.incl (A.base (A.unit j) i • x) = _
      rw [A.unit_coord]
      split <;> simp
    have one : t z = A.ext z i • A.incl x := by
      nth_rw 1 [← A.expand z]
      simp [map_sum,map_smul,onUnit]
    have c := H.smul_mem (A.ext z i)⁻¹ (r z hz)
    rwa [one,inv_smul_smul₀ hi] at c
  apply top_unique
  intro y _
  rw [←A.expand y]
  exact H.sum_mem (fun j _ => H.smul_mem _ (hit _))

theorem descend (e : A.Extends ρ α) (h : IrreducibleOver C (additive α)) :
    IrreducibleOver K ρ := by
  intro U st
  by_cases b : U = ⊥
  · exact Or.inl b
  right
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  let L := Submodule.span C (A.incl '' (U : Set V))
  have stable (g : G) (z : Z) (hz : z ∈ L) : α g z ∈ L := by
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y,hy,rfl⟩ := hy
      rw [e g]
      exact Submodule.subset_span ⟨_,st g y hy,rfl⟩
    | zero => rw [map_zero]; exact L.zero_mem
    | add u v _ _ a b => rw [map_add]; exact L.add_mem a b
    | smul c y _ a => rw [map_smul]; exact L.smul_mem c a
  have all : L = ⊤ := by
    apply (h L stable).resolve_left
    intro z
    have r : A.incl x ∈ L := Submodule.subset_span ⟨x,hx,rfl⟩
    rw [z,Submodule.mem_bot] at r
    exact nx (A.injective (r.trans (map_zero _).symm))
  obtain ⟨l,hl⟩ := SmallIndex.prescribed (K := K) (1 : C) one_ne_zero 1
  have back (z : Z) (hz : z ∈ L) : ∀ c : C, A.proj l (c • z) ∈ U := by
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y,hy,rfl⟩ := hy
      intro c
      rw [A.project_scale]
      exact U.smul_mem _ hy
    | zero => intro c; rw [smul_zero,map_zero]; exact U.zero_mem
    | add u v _ _ a b => intro c; rw [smul_add,map_add]; exact U.add_mem (a c) (b c)
    | smul c y _ a => intro t; rw [smul_smul]; exact a _
  apply top_unique
  intro y _
  have m := back (A.incl y) (by rw [all]; trivial) 1
  rwa [A.project_scale,hl,one_smul] at m

end ScalarChart
end QIso.Supplement
