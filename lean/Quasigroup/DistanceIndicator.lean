import Quasigroup.DistanceMinimum

/-! Every nonempty joint cell of r phases of additive degree at most a over a prime field has density at least p^(-ar). -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {I : Type i} {Y : Type w} [Fintype X] [Fintype I]

def fibre (q : I → X → Y) (x : X) :=
  univ.filter fun y => ∀ i, q i y = q i x

omit [AddCommGroup X] in
theorem mem_fibre {q : I → X → Y} {x y : X} :
    y ∈ fibre q x ↔ ∀ i, q i y = q i x := by simp [fibre]

variable [Fact p.Prime] (q : I → X → ZMod p) (x : X)

def code (y : X) : ZMod p := ∏ i, (1-(q i y-q i x)^(p-1))

omit [Fintype X] in
theorem code_degree (u : ∀ i, Degree a (q i)) :
    Degree (a*Fintype.card I*(p-1)) (code q x) := by
  have e : a*Fintype.card I*(p-1) = a*(p-1)*(univ : Finset I).card := by
    rw [card_univ,mul_right_comm]
  rw [e]
  exact Degree.prod univ (fun i y => 1-(q i y-q i x)^(p-1))
    (fun i => (Degree.const _ _).sub (((u i).sub (Degree.const _ (q i x))).pow _))

omit [AddCommGroup X] in
theorem code_support : nz (code q x) = fibre q x := by
  ext y
  rw [member,mem_fibre,code,prod_ne_zero_iff]
  constructor
  · intro h i
    by_contra v
    exact h i (mem_univ _) (by rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr v),sub_self])
  intro h i _
  have a := (Fact.out : p.Prime).one_lt
  rw [h i,sub_self,zero_pow (by omega : p-1 ≠ 0),sub_zero]
  exact one_ne_zero

variable [Module (ZMod p) X]

theorem prime (u : ∀ i, Degree a (q i)) :
    Fintype.card X ≤ p^(a*Fintype.card I)*(fibre q x).card := by
  rw [← code_support]
  apply minimum _ (code_degree q x u)
  exact ⟨x,(member _ _).mp (by rw [code_support]; exact mem_fibre.mpr (fun _ => rfl))⟩

end QIso.Distance

