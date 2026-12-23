import Quasigroup.VectorChart
import Quasigroup.RowActions

/-! A normal elementary abelian kernel acts on itself by conjugation.
Conjugation in the extension yields linear maps, independent of lifts,
without choosing any multiplicative section. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t
variable {I : Type u} {K : I → Type v} [∀ i, Group (K i)]
    {J : Type w} {strip : J → Finset I} {p : ℕ}

variable {G : Type t} [Group G] {B : Type*} [Group B]
    {E : I → Type v} [∀ i, AddCommGroup (E i)]

structure Kernel (E : I → Type v) [∀ i, AddCommGroup (E i)] (π : G →* B) where
  shift : Space E → G
  add : ∀ x y, shift (x+y) = shift x * shift y
  inj : Function.Injective shift
  range : ∀ g, π g = 1 ↔ ∃ x, shift x = g

variable {π : G →* B}

def Chart.kernel (c : Chart p K) (ι : (∀ i, K i) →* G) (inj : Function.Injective ι)
    (eq : π.ker = ι.range) : Kernel c.E π where
  shift x := ι (c.encode x)
  add x y := by
    rw [← map_mul]
    exact congrArg ι (funext fun i => c.plus i _ _)
  inj := inj.comp c.encode.injective
  range g := by
    rw [← MonoidHom.mem_ker,eq,MonoidHom.mem_range]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨c.encode.symm y,by rw [Equiv.apply_symm_apply]⟩
    exact fun ⟨x,h⟩ => ⟨_,h⟩

theorem Chart.retains {α : Type u} [Fintype α] {P : Table α} {V : Family P} {a : ℕ}
    {K : V.Names → Type v} [∀ i, Group (K i)] [Fact p.Prime]
    (c : Chart p K) {A : V.Groups a K} (h : Family.Maintains A) :
    Family.Retained (c.equations A) :=
  h.linear _ (fun i => c.e i) c.zero (fun i => (c.e i).injective) (fun _ _ hx => hx)

namespace Kernel
variable (N : Kernel E π)

theorem zero : N.shift 0 = 1 := by
  have e := N.add 0 0
  rw [add_zero] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

theorem neg (x : Space E) : N.shift (-x) = (N.shift x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← N.add,neg_add_cancel,N.zero])

theorem sub (x y : Space E) : N.shift (x-y) = N.shift x * (N.shift y)⁻¹ := by
  rw [sub_eq_add_neg,N.add,N.neg]

theorem projected (x : Space E) : π (N.shift x) = 1 := (N.range _).mpr ⟨x,rfl⟩

theorem fiber (g h : G) (e : π g = π h) : ∃ x, g = N.shift x * h := by
  obtain ⟨x,hx⟩ := (N.range (g*h⁻¹)).mp (by rw [map_mul,map_inv,e,mul_inv_cancel])
  exact ⟨x,by rw [hx,inv_mul_cancel_right]⟩

theorem moved (g : G) (x : Space E) : ∃ y, N.shift y = g * N.shift x * g⁻¹ :=
  (N.range _).mp (by rw [map_mul,map_mul,N.projected,map_inv,mul_one,mul_inv_cancel])

def push (g : G) : Space E →+ Space E where
  toFun x := (N.moved g x).choose
  map_zero' := by
    apply N.inj
    rw [(N.moved g 0).choose_spec,N.zero,mul_one,mul_inv_cancel]
  map_add' x y := by
    apply N.inj
    rw [(N.moved g _).choose_spec,N.add,N.add,(N.moved g _).choose_spec,
      (N.moved g _).choose_spec]
    group

def action (p : ℕ) [∀ i, Module (ZMod p) (E i)] (g : G) : Module.End (ZMod p) (Space E) :=
  (N.push g).toZModLinearMap p

theorem conjugate (p : ℕ) [∀ i, Module (ZMod p) (E i)] (g : G) (x : Space E) :
    N.shift (N.action p g x) = g * N.shift x * g⁻¹ := (N.moved g x).choose_spec

variable (p : ℕ) [∀ i, Module (ZMod p) (E i)]

theorem commute (g : G) (x : Space E) :
    N.shift (N.action p g x) * g = g * N.shift x := by
  rw [N.conjugate,inv_mul_cancel_right]

theorem id : N.action p 1 = LinearMap.id := by
  ext x : 1
  apply N.inj
  rw [N.conjugate,one_mul,inv_one,mul_one,LinearMap.id_apply]

theorem mul (g h : G) :
    N.action p (g*h) = (N.action p g).comp (N.action p h) := by
  ext x : 1
  apply N.inj
  rw [LinearMap.comp_apply,N.conjugate,N.conjugate,N.conjugate]
  group

theorem central (y : Space E) : N.action p (N.shift y) = LinearMap.id := by
  ext x : 1
  apply N.inj
  rw [N.conjugate,← N.add,add_comm,N.add,mul_inv_cancel_right,LinearMap.id_apply]

theorem independent {g h : G} (e : π g = π h) : N.action p g = N.action p h := by
  obtain ⟨x,rfl⟩ := N.fiber g h e
  rw [N.mul,N.central,LinearMap.id_comp]

end Kernel
end QIso.Glue.Active
