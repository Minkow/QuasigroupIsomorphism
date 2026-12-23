import Quasigroup.CutBundleProduct

/-! One column represents its full class exactly when its kernel lies in every kernel in that class. The condition is one-sided. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))
    (pf : Perfect (⊤ : Subgroup G))
    (sep : ∀ x y, (∀ i, π i x = π i y) → x = y)

variable {J : Finset I} (e : Choice π J)

def LeastKernels (π : ∀ i, G →* X i) (J : Finset I) : Prop :=
  ∀ j : J, ∀ i, scalar π i = scalar π j.val → (π j.val).ker ≤ (π i).ker

include q onto e

include pf in
theorem isolate_row (j : J) (x : G) :
    ∃ y : G, (∀ i, scalar π i = scalar π j.val → π i y = π i x) ∧
      (∀ k : J, k ≠ j → π k.val y = 1) := by
  obtain ⟨y,h⟩ := full_classes π q onto pf e (Pi.mulSingle j (bundled π j.val x))
  refine ⟨y,fun i hi => ?_,fun k hk => ?_⟩
  · have v := congrFun h j
    rw [Pi.mulSingle_eq_same] at v
    exact congrArg (evaluate π j.val i hi) v
  have v := congrFun h k
  rw [Pi.mulSingle_eq_of_ne hk] at v
  exact congrArg (evaluate π k.val k.val rfl) v

include pf in
theorem least_of_injective (inj : Function.Injective (sample π J)) : LeastKernels π J := by
  intro j i a x hx
  obtain ⟨y,u,v⟩ := isolate_row π q onto pf e j x
  have z : sample π J y = 1 := by
    funext k
    change π k.val y = 1
    by_cases h : k = j
    · subst k
      rw [u _ rfl,MonoidHom.mem_ker.mp hx]
    exact v _ h
  have t : y = 1 := inj (z.trans (map_one _).symm)
  rw [MonoidHom.mem_ker,←u i a,t,map_one]

include sep in
theorem injective_of_least (h : LeastKernels π J) : Function.Injective (sample π J) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  apply sep
  intro i
  rw [map_one]
  by_cases a : scalar π i = ⊤
  · exact (trivial_row π q onto a).elim _ _
  obtain ⟨j,b,c⟩ := e.covers i a
  exact MonoidHom.mem_ker.mp (h ⟨j,b⟩ i c.symm
    (MonoidHom.mem_ker.mpr (congrFun (MonoidHom.mem_ker.mp hx) ⟨j,b⟩)))

include pf sep in
theorem exact_iff : Function.Injective (sample π J) ↔ LeastKernels π J :=
  ⟨least_of_injective π q onto pf e,injective_of_least π q onto sep e⟩

end QIso.Cut

