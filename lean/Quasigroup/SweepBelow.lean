import Quasigroup.SweepSelect

/-! Restrict a family to a smaller answer and take ordered pairs. Cartesian powers use the same coset parameter in both coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}

namespace Motion
variable (F : Motion s X Y)

def below {s' : State G} (i : ∀ g, Has s' g → Has s g) : Motion s' X Y where
  act g h := F.act g (i g h)
  triple u v w t e := F.triple (i _ u) (i _ v) (i _ w) (i _ t) e

def pairs : Motion s (X × X) (Y × Y) where
  act g h := prodCongr (F.act g h) (F.act g h)
  triple := by
    intro a b c d u v w t e x y h
    exact Prod.ext (F.triple u v w t e x.1 y.1 (congrArg Prod.fst h))
      (F.triple u v w t e x.2 y.2 (congrArg Prod.snd h))

def letters : Motion s (X ⊕ X × X) (Y ⊕ Y × Y) where
  act g h := sumCongr (F.act g h) (F.pairs.act g h)
  triple := by
    intro a b c d u v w t e x y h
    rcases x with x|x <;> rcases y with y|y <;>
      simp only [sumCongr_apply,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,
        Sum.inr.injEq,reduceCtorEq] at h ⊢
    · exact F.triple u v w t e x y h
    exact F.pairs.triple u v w t e x y h

end Motion

end QIso.Sweep

