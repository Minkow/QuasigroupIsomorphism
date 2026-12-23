import Supplement.ComponentSimple

/-!
# An integer bound on automorphisms of the section

At each component we record the image component and two elements in
that image. The ambient element set is never charged for these elements.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Component
open Subgroup Socle Diagonal
universe v
variable {F : Type v} [Group F] {S : Subgroup F}

theorem aut_bound [Finite F] (two : Factors.PairGeneration.{v})
    (a : Atom S) (na : Nonabelian S) (b : Component S) :
    Nat.card (MulAut S) ≤
      (Nat.card (Component S) * Nat.card b.val ^ 2) ^ Nat.card (Component S) := by
  let r (i : Component S) := Classical.choice (Finite.card_eq.mp (same_order a na i b))
  have sep (i j : Component S) (u : i.val) (v : j.val) (e : i = j) (h : r i u = r j v) :
      u.val = v.val := by
    subst j
    exact congrArg Subtype.val ((r i).injective h)
  have gen (i : Component S) : ∃ x y : i.val, Subgroup.closure {x,y} = ⊤ := by
    letI := simple a i
    exact two i.val (nonabelian a na i)
  choose x y hgen using gen
  let code (e : MulAut S) (i : Component S) :=
    (i.shift e,r (i.shift e) (i.transport e (x i)),r (i.shift e) (i.transport e (y i)))
  have inj : Function.Injective code := by
    intro e d h
    have m : e.toMonoidHom.eqLocus d.toMonoidHom = ⊤ := by
      apply all_top a b
      intro i
      have p := congrFun h i
      have eq : i.shift e = i.shift d := congrArg Prod.fst p
      have w : e.toMonoidHom.comp i.val.subtype = d.toMonoidHom.comp i.val.subtype := by
        apply MonoidHom.eq_of_eqOn_dense (hgen i)
        intro u hu
        rcases hu with rfl|hu
        · exact sep _ _ (i.transport e (x i)) (i.transport d (x i)) eq
            (congrArg Prod.fst (congrArg Prod.snd p))
        obtain rfl : u = y i := hu
        exact sep _ _ (i.transport e (y i)) (i.transport d (y i)) eq
          (congrArg Prod.snd (congrArg Prod.snd p))
      intro z hz
      exact DFunLike.congr_fun w ⟨z,hz⟩
    exact MulEquiv.ext (fun z => show z ∈ e.toMonoidHom.eqLocus d.toMonoidHom by rw [m]; trivial)
  have h := Nat.card_le_card_of_injective code inj
  rwa [Nat.card_fun,Nat.card_prod,Nat.card_prod,←sq] at h

end QIso.Supplement.Index.Component
