import Quasigroup.PassRename
import Quasigroup.GeneratedBatches

/-! The identifying data for the first successful exit are a table
isomorphism and its action on the current orbit names, including
the root and the marked set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset Probe
universe u v w y a d
variable {α : Type u} {β : Type v} {Ω : Type w} {Γ : Type y}
    [Fintype α] [Fintype β] [DecidableEq Ω] [DecidableEq Γ] [Fintype Ω] [Fintype Γ]
    {P : Table α} {Q : Table β} {C M s k b : ℕ}
    {A : Finset Ω} {B : Finset Γ} {G : OrbitData P Ω C M} {J : OrbitData Q Γ C M}

structure Correspondence (G : OrbitData P Ω C M) (J : OrbitData Q Γ C M)
    (A : Finset Ω) (B : Finset Γ) where
  e : α ≃ β
  iso : P.Iso Q e
  w : Marked A B
  zero : w.e G.root = J.root
  name : ∀ x, w.e (G.index x) = J.index (e x)

namespace Correspondence
variable (f : Correspondence G J A B)

theorem occurs (i j t : Ω) :
    Occurs P G.index i j t ↔ Occurs Q J.index (f.w.e i) (f.w.e j) (f.w.e t) := by
  constructor
  · rintro ⟨x,y,rfl,rfl,rfl⟩
    exact ⟨_,_,(f.name x).symm,(f.name y).symm,by rw [← f.iso, f.name]⟩
  rintro ⟨x',y',a,b,c⟩
  obtain ⟨x,rfl⟩ := f.e.surjective x'
  obtain ⟨y,rfl⟩ := f.e.surjective y'
  rw [← f.iso,← f.name] at c
  exact ⟨x,y,f.w.e.injective ((f.name x).trans a),
    f.w.e.injective ((f.name y).trans b),f.w.e.injective c⟩

theorem aligned : f.w.Aligned G.root J.root G.third J.third := by
  refine ⟨f.zero,?_⟩
  intro x y
  ext t'
  obtain ⟨t,rfl⟩ := f.w.e.surjective t'
  simp [OrbitData.third,f.occurs]

include f in
theorem allows (k : ℕ) (fit : b+3 ≤ s) :
    G.Allows A s k b (neutral A b C) ↔ J.Allows B s k b (neutral B b C) :=
  f.aligned.checks fit k C

theorem rows (k : ℕ) (fit : b+3 ≤ s) (D : Stable A s)
    (computed : D.F = finalRows A k b C s G.root G.third (neutral A b C)) :
    ∃ E : Stable B s, f.w.Related D.F E.F ∧
      E.F = finalRows B k b C s J.root J.third (neutral B b C) := by
  have r := f.aligned.finalRows_eq fit k C
  obtain ⟨E,e⟩ := r.stable D computed
  exact ⟨E,by rwa [computed,e],e⟩

variable {D : Stable A s} {E : Stable B s} (H : OrbitRows P D C M)
    (H' : OrbitRows Q E C M)

theorem generation {X : Type a} {Y : Type d} [DecidableEq Y] (u : X ≃ Y)
    (i : X ↪ ↥A) (j : Y ↪ ↥B) (names : ∀ x, f.w.sub (i x) = j (u x))
    (hi : H.index = G.index) (hr : H.root = G.root)
    (hi' : H'.index = J.index) (hr' : H'.root = J.root) (S : Finset X) :
    (H.generated i S).image f.e = H'.generated j (S.image u) := by
  let T := {x | G.index x = G.root ∨ ∃ y ∈ S, G.index x = (i y).val}
  have a : f.e '' T =
      {x | J.index x = J.root ∨ ∃ y ∈ S.image u, J.index x = (j y).val} := by
    ext x'
    obtain ⟨x,rfl⟩ := f.e.surjective x'
    have m (y : X) : (j (u y)).val = f.w.e (i y).val := by rw [← names]; rfl
    rw [f.e.image_eq_preimage,Set.mem_preimage,f.e.symm_apply_apply]
    simp only [T,Set.mem_setOf_eq,← f.name,← f.zero,f.w.e.injective.eq_iff,
      exists_mem_image,m]
  apply Marked.filtered f.e
  intro x
  rw [hi,hr,hi',hr']
  change x ∈ P.gen T ↔ _
  rw [← a,← P.gen_map Q f.iso,f.e.image_eq_preimage,Set.mem_preimage,f.e.symm_apply_apply]

end Correspondence
end QIso.Geometry
