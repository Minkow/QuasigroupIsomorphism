import Quasigroup.SliceLiftBack

/-! A perfect subgroup in the pullback lies in the graph of the given central lift on its axis. Its map back to the original axis is injective. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000

open Separation.Cover
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]
    (sur : Function.Surjective π) (perf : ∀ i, Perfect (⊤ : Subgroup (W i)))
variable {n : ℕ} {i : ι}
    (j : component π n i →* W i) (over : ∀ h, z i (j h) = read π (component π n) i h)
    (cen : Extension.Central (z i).ker)

include sur perf over cen

theorem graph :
    j.comp (returnTo (z := z) sur perf i n) = localMap π z i := by
  apply Extension.unique (z i) cen (local_perfect π z i)
  intro x
  rw [MonoidHom.comp_apply,over,compatible]

theorem faithful_back : Function.Injective (returnTo (z := z) sur perf i n) := by
  intro x y eq
  have a := congrArg j eq
  change j.comp (returnTo (z := z) sur perf i n) x =
    j.comp (returnTo (z := z) sur perf i n) y at a
  rw [graph sur perf j over cen] at a
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg Subtype.val eq
  change up π z x.val = up π z y.val
  funext k
  by_cases e : i = k
  · subst k; exact a
  have c := components (up_sur π z sur) perf (stage π z)
  rw [c.off _ _ x.property _ e,c.off _ _ y.property _ e]

theorem kernel_inherits (pg : IsPGroup p j.ker) : IsPGroup p (localMap π z i).ker := by
  rw [←graph sur perf j over cen]
  let r := returnTo (z := z) sur perf i n
  let u := (r.comp (j.comp r).ker.subtype).codRestrict j.ker (fun x => x.property)
  exact pg.of_injective u (fun _ _ h => Subtype.ext
    (faithful_back sur perf j over cen (congrArg Subtype.val h)))

end QIso.SliceLift

