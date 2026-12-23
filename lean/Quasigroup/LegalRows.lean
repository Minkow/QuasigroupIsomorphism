import Quasigroup.BatchKernel

/-! Laws of the legal lifts of single rows over the surviving base.
Legality is indexed by the target row. The two factors of a product
are tested at j and its pullback, respectively. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Gluing
universe u v w t s
variable {I : Type u} {J : Type w} {strip : J → Finset I} {p : ℕ} [Fact p.Prime]
    {G : Type t} [Group G] {B : Type s} [Group B] {π : G →* B}
    {E : I → Type v} [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod p) (E i)]
    {N : Kernel E π} {L : Rows (ZMod p) E strip}

structure Laws (N : Kernel E π) (L : Rows (ZMod p) E strip) where
  back : G → J → J
  id : back 1 = _root_.id
  mul : ∀ g h, back (g*h) = back h ∘ back g
  fixed : ∀ x, back (N.shift x) = _root_.id
  ok : G → J → Prop
  combine : ∀ g h j, ok g j → ok h (back g j) → ok (g*h) j
  inv : ∀ g j, ok g j → ok g⁻¹ (back g j)
  localLift : ∀ g j, ∃ x, ok (N.shift x * g) j
  rows : ∀ x j, ok (N.shift x) j ↔ Gluing.read (ZMod p) E (strip j) x ∈ L.legal j

namespace Laws
variable (U : Laws N L)

theorem source (x : Space E) (g : G) : U.back (N.shift x*g) = U.back g := by
  rw [U.mul,U.fixed,Function.comp_id]

theorem boundary (x : Space E) (j : J) : U.ok (N.shift x) j ↔ L.boundary x j = 0 :=
  (U.rows x j).trans (Submodule.Quotient.mk_eq_zero _).symm

theorem unique {g : G} {j : J} {x y : Space E} (hx : U.ok (N.shift x*g) j) :
    U.ok (N.shift y*g) j ↔ L.boundary y j = L.boundary x j := by
  rw [← sub_eq_zero,← Pi.sub_apply,← map_sub,← U.boundary,N.sub]
  constructor
  · intro hy
    have ok := U.combine _ _ _ hy
      (show U.ok (N.shift x*g)⁻¹ (U.back (N.shift y*g) j) by
        rw [U.source,← U.source x g]
        exact U.inv _ _ hx)
    rwa [mul_inv_rev,mul_assoc,← mul_assoc g,mul_inv_cancel,one_mul] at ok
  intro hd
  have a := U.combine _ _ _ hd (by
    rw [← N.sub,U.fixed]
    exact hx : U.ok (N.shift x*g) (U.back (N.shift y*(N.shift x)⁻¹) j))
  rwa [mul_assoc,inv_mul_cancel_left] at a

theorem compatible (g : G) : L.compatible (N.action p g) (U.back g) := by
  intro x j hx
  obtain ⟨y,hy⟩ := U.localLift g j
  let a := N.shift y * g
  have ha : U.ok a j := hy
  have hb : U.ok (N.shift x) (U.back a j) := by
    rw [show U.back a = _ from U.source y g,U.rows]
    exact hx
  have hc := U.combine a (N.shift x) j ha hb
  have he : U.ok (a⁻¹) (U.back (a * N.shift x) j) := by
    rw [U.mul,U.fixed,Function.id_comp]
    exact U.inv _ _ ha
  have hd := U.combine _ _ _ hc he
  rw [← N.conjugate p,N.independent p (show π a = π g by
    unfold a; rw [map_mul,N.projected,one_mul]),U.rows] at hd
  exact hd

def onD (g : G) := L.move (N.action p g) (U.back g)

theorem on_id : U.onD 1 = LinearMap.id := by
  rw [onD,U.id,N.id,L.identity]

theorem on_mul (g h : G) : U.onD (g*h) = (U.onD g).comp (U.onD h) := by
  rw [onD,N.mul,U.mul,L.comp _ _ _ _ (U.compatible g) (U.compatible h)]
  rfl

theorem active (x : Space E) : U.onD (N.shift x) = LinearMap.id := by
  rw [onD,N.central,U.fixed,L.identity]

theorem descends {g h : G} (e : π g = π h) : U.onD g = U.onD h := by
  obtain ⟨x,rfl⟩ := N.fiber g h e
  rw [U.on_mul,U.active,LinearMap.id_comp]

theorem intertwine (g : G) (x : Space E) :
    L.boundary (N.action p g x) = U.onD g (L.boundary x) :=
  L.intertwine _ _ (U.compatible g) x

def act : DistribMulAction G (Space L.D) where
  smul g y := U.onD g y
  one_smul y := DFunLike.congr_fun U.on_id y
  mul_smul g h y := DFunLike.congr_fun (U.on_mul g h) y
  smul_zero g := map_zero (U.onD g)
  smul_add g x y := map_add (U.onD g) x y

end Laws
end QIso.Glue.Active
