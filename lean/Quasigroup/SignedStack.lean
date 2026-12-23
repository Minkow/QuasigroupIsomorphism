import Quasigroup.ProtectedForms

/-! Two frames with no pinned vectors can be combined at the price of
one additional form, the first summand of the orthogonal sum. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Module Congruence Congruence.Pairing
universe u v w t l r m i j
variable {k : Type u} [Field k]
  {X : Type v} [AddCommGroup X] [Module k X]
  {Y : Type w} [AddCommGroup Y] [Module k Y]
  {δ : Type i} {ε : Type j}

def sumPairing (J : Pairing k X) (L : Pairing k Y) : Pairing k (X × Y) where
  form := J.form.comp (LinearMap.fst ..) (LinearMap.fst ..) +
    L.form.comp (LinearMap.snd ..) (LinearMap.snd ..)
  sym := by
    constructor
    intro v w
    change J.form v.1 w.1 + L.form v.2 w.2 = J.form w.1 v.1 + L.form w.2 v.2
    rw [J.sym.eq,L.sym.eq]
  reg := by
    intro v m
    apply Prod.ext
    · apply J.reg
      intro x
      have t : J.form v.1 x + L.form v.2 0 = 0 := m (x,0)
      rwa [map_zero,add_zero] at t
    apply L.reg
    intro y
    have t : J.form v.1 0 + L.form v.2 y = 0 := m (0,y)
    rwa [map_zero,zero_add] at t

abbrev Static (k X δ : Type*) [Field k] [AddCommGroup X] [Module k X] :=
  Frame k X (Fin 0) δ

variable (D : Static k X δ) (E : Static k Y ε)

def stack : Static k (X × Y) (Option (δ ⊕ ε)) where
  J := sumPairing D.J E.J
  fixed
    | none => D.J.form.comp (LinearMap.fst ..) (LinearMap.fst ..)
    | some (.inl i) => (D.fixed i).comp (LinearMap.fst ..) (LinearMap.fst ..)
    | some (.inr j) => (E.fixed j).comp (LinearMap.snd ..) (LinearMap.snd ..)
  pins := Fin.elim0

theorem stacked {g : (End k (X × Y))ˣ} {a : (End k X)ˣ} {b : (End k Y)ˣ}
    (left : a ∈ D.group) (right : b ∈ E.group)
    (law : ∀ z, g.val z = (a.val z.1,b.val z.2)) : g ∈ (stack D E).group := by
  refine ⟨⟨?_,?_⟩,fun i => Fin.elim0 i⟩
  · intro x y
    rw [law,law]
    exact congrArg₂ (· + ·) (left.1.1 x.1 y.1) (right.1.1 x.2 y.2)
  rintro (_|i) x y <;> rw [law,law]
  · exact (left.1.1 _ _).symm
  rcases i with i|j
  · exact left.1.2 i _ _
  exact right.1.2 j _ _

theorem pairing_ext (J : Pairing k X) {x y : X}
    (h : ∀ z, J.form x z = J.form y z) : x = y := by
  apply sub_eq_zero.mp
  apply J.reg
  intro z
  rw [map_sub,LinearMap.sub_apply,h,sub_self]

end QIso.Signed
