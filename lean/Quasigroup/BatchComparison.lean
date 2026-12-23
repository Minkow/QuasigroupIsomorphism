import Quasigroup.IndependentProduct

/-! Individual comparisons determine the initial comparison coset.
The target can have a different underlying type. A fixed bijection
identifies its points, without assuming it respects multiplication. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Equiv Active Finset
universe u v w t
variable {α G : Type u} [Group G] {P : Table α} {V : Family P}
    {β : Type v} {σ : Type w} {τ : Type t} {arity : σ → ℕ}

namespace Base
variable (U : Base V G)

variable (c : Paint α arity τ)

variable (Q : Table β) (d : Paint β arity τ) (e : α ≃ β)

def allowed (p : Perm α) :=
  (∃ g, U.Compatible g p) ∧ Global P Q c d (p.trans e)

def feasible (g : G) := ∀ i : V.Names,
  ∃ p, U.Compatible g p ∧ Test P Q c d (p.trans e) (V.row {i})

variable {U Q c d e} {g h : G} {p q : Perm α}

theorem allowed.necessity (ok : U.allowed c Q d e p) : ∃ g, U.feasible c Q d e g := by
  obtain ⟨⟨g,a⟩,b⟩ := ok
  exact ⟨g,fun i => ⟨p,a,Test.localize b _⟩⟩

theorem quotient (valid : U.comparisons Q c d e g p)
    (other : U.comparisons Q c d e h q) : (g⁻¹*h,p⁻¹*q) ∈ U.single c := by
  haveI : Nonempty α := ⟨V.H.present.choose⟩
  have src := valid.1.inv.mul other.1
  refine ⟨src,fun i => ?_⟩
  let k := U.names.ρ (g⁻¹*h) i
  have eq : (p.trans e) '' V.row {k} = (q.trans e) '' V.row {i} := by
    rw [Test.image,Test.image,valid.1.maps,other.1.maps]
    have t : U.names.ρ g k = U.names.ρ h i := by
      unfold k
      rw [map_mul,map_inv,Perm.mul_apply,Perm.apply_inv_self]
    rw [t]
  have back := (valid.2 k).symm
  rw [eq] at back
  exact ((other.2 i).trans back).congr (fun x _ => by
    change p.symm (e.symm (e (q x))) = p.symm (q x)
    rw [Equiv.symm_apply_apply])

theorem coset_test (valid : U.comparisons Q c d e g p) (h : G) (q : Perm α) :
    U.comparisons Q c d e h q ↔ (h,q) ∈ coset (g,p) (U.single c) := by
  refine ⟨quotient valid,fun k => ?_⟩
  obtain ⟨⟨l,r⟩,m,eq⟩ := mem_coset.mp k
  have pair : g*l = h ∧ p*r = q := Prod.mk.inj eq
  rcases pair with ⟨rfl,rfl⟩
  have a : U.Compatible l r := m.1
  refine ⟨valid.1.mul a,fun i => ?_⟩
  have t : Test P P c c r (V.row {i}) := m.2 i
  exact t.trans (g := p.trans e) (by rw [a.maps]; exact valid.2 _)

theorem covers (valid : U.comparisons Q c d e g p) (q : Perm α) :
    U.allowed c Q d e q ↔
      ∃ x, p*x = q ∧ (U.action c).answer Q c d (p.trans e) x := by
  constructor
  · rintro ⟨⟨h,a⟩,b⟩
    have mem := quotient valid (h := h) (q := q) ⟨a,fun _ => Test.localize b _⟩
    have e₀ : (p⁻¹*q).trans (p.trans e) = q.trans e := by ext; simp
    exact ⟨p⁻¹*q,mul_inv_cancel_left p q,⟨⟨_,mem⟩,rfl⟩,by rwa [e₀]⟩
  rintro ⟨x,rfl,⟨z,rfl⟩,b⟩
  exact ⟨⟨_,valid.1.mul (U.valid c z)⟩,b⟩

end Base
end QIso.Glue.Family
