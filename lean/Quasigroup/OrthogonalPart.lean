import Quasigroup.HyperbolicPath

/-! Split off a common nondegenerate summand. The two ambient
spaces can differ. Only the smaller perpendicular complements
are used by the recursive comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w l
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

variable {U : Type l} [AddCommGroup U] [Module K U]
    {B : Form K V} {C : Form K W} {H : U → U → K}

structure Part (B : Form K V) (H : U → U → K) where
  put : U →ₗ[K] V
  read : V →ₗ[K] U
  back : ∀ a, read (put a) = a
  equation : ∀ a v, B (put a) v = H a (read v)
  regular : ∀ b, (∀ a, H a b = 0) → b = 0

namespace Part
variable (D : Part B H)
abbrev rest := LinearMap.ker D.read

theorem orth (v : V) : v ∈ D.rest ↔ ∀ a, B (D.put a) v = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e a
    rw [D.equation,e,← map_zero D.read,← D.equation,B.zero_right]
  intro h
  exact D.regular _ (fun a => (D.equation a v).symm.trans (h a))

def remainder (v : V) : D.rest :=
  ⟨v - D.put (D.read v),LinearMap.mem_ker.mpr (by rw [map_sub,D.back,sub_self])⟩

def split : (U × D.rest) ≃ₗ[K] V where
  toFun z := D.put z.1 + z.2.val
  invFun v := (D.read v,D.remainder v)
  left_inv := by
    rintro ⟨a,b⟩
    have e : D.read (D.put a + b.val) = a := by
      rw [map_add,D.back,LinearMap.mem_ker.mp b.property,add_zero]
    refine Prod.ext e (Subtype.ext ?_)
    change D.put a + b.val - D.put (D.read (D.put a + b.val)) = b.val
    rw [e,add_sub_cancel_left]
  right_inv v := add_sub_cancel _ _
  map_add' z w := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,Submodule.coe_add]
    abel
  map_smul' a z := by
    simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Submodule.coe_smul,
      smul_add,RingHom.id_apply]

theorem apply (u : U) (x : D.rest) : D.split (u,x) = D.put u + x.val := rfl

def reduced : Form K D.rest where
  σ := B.σ
  ε := B.ε
  val x y := B x.val y.val
  add x y z := B.add x.val y.val z.val
  scale a x y := B.scale a x.val y.val
  swap x y := B.swap x.val y.val
  reg x h := by
    apply Subtype.ext
    apply B.reg
    intro v
    obtain ⟨⟨u,t⟩,rfl⟩ := D.split.surjective v
    rw [D.apply,B.add,B.flip_zero ((D.orth _).mp x.property u),zero_add]
    exact h t

theorem separate (u v : U) (x y : D.rest) :
    B (D.split (u,x)) (D.split (v,y)) = H u v + D.reduced x y := by
  rw [D.apply,D.apply,B.add_left,B.add,B.add,(D.orth _).mp y.property u,
    B.flip_zero ((D.orth _).mp x.property v),add_zero,zero_add,D.equation,D.back]
  rfl

theorem card : Nat.card V = Nat.card U * Nat.card D.rest :=
  (Nat.card_congr D.split.toEquiv).symm.trans (Nat.card_prod _ _)

theorem smaller [Finite V] [Finite U] [Nontrivial U] : Nat.card D.rest < Nat.card V := by
  rw [D.card]
  exact lt_mul_of_one_lt_left Nat.card_pos Finite.one_lt_card

end Part
end QIso.Sesqui
