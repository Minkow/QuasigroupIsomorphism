import Quasigroup.RowMotion

/-! Equivariance of the two predetermined lists. The implication
only needs block support and the intertwining equation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing
open Finset Module LinearMap Submodule
universe u v w x y
variable {k : Type u} [Field k] {I : Type v} {J : Type w}
    {E : I → Type x} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    {strip : J → Finset I}

variable {D : J → Type y} [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)]
    {T : Space E →ₗ[k] Space D} {f : Space E →ₗ[k] Space E}
    {g : Space D →ₗ[k] Space D} {p : I → I} {q : J → J} {a : ℕ}

theorem Based.transport [DecidableEq I] {S : Finset I} {l : Dual k (Space E)}
    (h : Based S l) (move : BlockMap f p) : Based (S.image p) (f.dualMap l) :=
  fun x hx => h _ fun i hi => move x i (hx _ (mem_image_of_mem _ hi))

structure Motion (T : Space E →ₗ[k] Space D) (f : Space E →ₗ[k] Space E)
    (g : Space D →ₗ[k] Space D) (p : I → I) (q : J → J) : Prop where
  first : BlockMap f p
  second : BlockMap g q
  rel : ∀ x, T (f x) = g (T x)

namespace Motion
variable [DecidableEq I] [DecidableEq J] (h : Motion T f g p q)
include h

omit [DecidableEq I] [DecidableEq J] in
theorem dual (l : Dual k (Space D)) : T.dualMap (g.dualMap l) = f.dualMap (T.dualMap l) := by
  ext x
  simp only [dualMap_apply,h.rel]

theorem push {S : Finset I} {l : Dual k (Space D)} (e : l ∈ listed T a S) :
    g.dualMap l ∈ listed T a (S.image p) := by
  obtain ⟨⟨R,r,u⟩,t⟩ := e
  refine ⟨⟨R.image q,card_image_le.trans r,u.transport h.second⟩,?_⟩
  rw [h.dual]
  exact t.transport h.first

theorem detector (a : ℕ) (S : Finset I) :
    (detected T (listed T a S)).map g.dualMap ≤ detected T (listed T a (S.image p)) := by
  apply le_trans (Submodule.map_inf_le _)
  apply inf_le_inf
  · rw [Submodule.map_span]
    exact Submodule.span_mono (by rintro _ ⟨l,e,rfl⟩; exact h.push e)
  rintro _ ⟨l,hl,rfl⟩
  change T.dualMap l = 0 at hl
  rw [LinearMap.mem_ker]
  rw [h.dual,hl,map_zero]

theorem stable (a : ℕ) : (Z T a).map g.dualMap ≤ Z T a := by
  rw [Z,Submodule.map_iSup]
  apply iSup_le
  intro S
  rw [Submodule.map_iSup]
  apply iSup_le
  intro cap
  exact (h.detector a S).trans (le_iSup_of_le (S.image p)
    (le_iSup_of_le (card_image_le.trans cap) le_rfl))

theorem annihilator {m : Space D} (hm : m ∈ (Z T a).dualCoannihilator) :
    g m ∈ (Z T a).dualCoannihilator :=
  (mem_dualCoannihilator _).mpr fun _ hl =>
    (mem_dualCoannihilator _).mp hm _ (h.stable a (Submodule.mem_map_of_mem hl))

omit [DecidableEq I] [DecidableEq J] in
theorem preserves_image {y : Space D} (hy : y ∈ LinearMap.range T) : g y ∈ LinearMap.range T := by
  obtain ⟨x,rfl⟩ := hy
  exact ⟨f x,h.rel x⟩

end Motion
end QIso.Gluing
