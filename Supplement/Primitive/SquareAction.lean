import Supplement.Primitive.SquareNormal

/-!
# The product action on a square

Two independent coordinates give transitivity. Faithfulness on
the simple section suffices to detect the entire kernel.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}
variable {f : T →* G}
namespace Square
open SemidirectProduct
open MulAction
variable {X : Type u} [MulAction G X]

def act (w : W G) (p : X × X) : X × X :=
  if w.right = 1 then (w.left.1 • p.1,w.left.2 • p.2) else (w.left.1 • p.2,w.left.2 • p.1)

def action : MulAction (W G) (X × X) where
  smul := act
  one_smul x := by change act (1 : W G) x = x; simp [act]
  mul_smul := by
    rintro ⟨⟨a,b⟩,u⟩ ⟨⟨c,d⟩,v⟩ ⟨x,y⟩
    change act (_ * _ : W G) (x,y) = act _ (act _ (x,y))
    rcases Int.units_eq_one_or u with rfl|rfl <;> rcases Int.units_eq_one_or v with rfl|rfl <;>
      simp [act,interchange,mul_smul]

attribute [local instance] action

theorem base_action (a b : G) (x y : X) : base a b • (x,y) = (a • x,b • y) := by
  change act _ _ = _
  simp [act,base]

theorem turn_action (x y : X) : turn G • (x,y) = (y,x) := by
  change act _ _ = _
  simp [act,turn]

theorem transitive [IsPretransitive G X] : IsPretransitive (W G) (X × X) := by
  constructor
  rintro ⟨x,y⟩ ⟨u,v⟩
  obtain ⟨a,rfl⟩ := exists_smul_eq G x u
  obtain ⟨b,rfl⟩ := exists_smul_eq G y v
  exact ⟨_,base_action a b x y⟩

theorem faithful [Nontrivial T] (s : Section (leftCopy.comp f))
    (k : Function.Injective (toPermHom G X)) :
    Function.Injective (toPermHom (W G) (X × X)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  by_contra nz
  have v := s.essential _ inferInstance nz
  obtain ⟨t,m⟩ := exists_ne (1 : T)
  have y := MonoidHom.mem_ker.mp (v ⟨t,rfl⟩)
  have b : f t = 1 := by
    apply k
    apply Perm.ext
    intro x
    have g : base (f t) 1 • (x,x) = (x,x) := DFunLike.congr_fun y (x,x)
    rw [base_action] at g
    exact (congrArg Prod.fst g).trans (one_smul G x).symm
  exact m (s.faithful (by simp [b]))

end Square

end QIso.Supplement.Primitive
