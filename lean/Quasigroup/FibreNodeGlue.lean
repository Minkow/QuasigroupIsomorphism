import Quasigroup.FibreNodeUpdate

/-! Record both actual endpoint lifts. Ternary composition uses the images of their respective source positions. This operation can be applied to adjacent pairs sharing a single intermediate lift. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreNode
open Consistency Glue Glue.Active Equiv
universe u
variable {I G H J X : Type u} [Group G] [Group H] {T : I → Type u} [∀ i, Group (T i)]
    {π : H →* G} {D : Extension T π} (B : Extension.Tests π J)
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 17000
variable [Fintype I] [∀ i, IsSimpleGroup (T i)] (na : ∀ i, Diagonal.Nonabelian (T i))

def Link (D : Extension T π) (B : Extension.Tests π J) (n : ℕ)
    (i j : I) (a b : H) (g : G) :=
  π a = g ∧ π b = g ∧ stage (D.relation B a) n i j a b

variable {n : ℕ} {i j k l : I} {a b c d e f : H} {g h r : G}

include na in
theorem join (u : D.move na c k = D.move na a i)
    (v : D.move na d l = D.move na b j)
    (x : Link D B n i j a b g) (y : Link D B n k l c d h) (z : Link D B n k l e f r) :
    Link D B n i j (e*c⁻¹*a) (f*d⁻¹*b) (r*h⁻¹*g) := by
  letI := D.onPositions na
  have step : Ternary (D.relation B) := D.ternary B na
  have eq : c • l = a • j := by
    change D.move na c l = D.move na a j
    rw [D.move_base na (y.1.trans y.2.1.symm),v,D.move_base na (x.2.1.trans x.1.symm)]
  refine ⟨by rw [map_mul,map_mul,map_inv,z.1,y.1,x.1],
    by rw [map_mul,map_mul,map_inv,z.2.1,y.2.1,x.2.1],?_⟩
  exact step.propagate n e c a i j k l e f c d a b u eq z.2.2 y.2.2 x.2.2

structure Route (D : Extension T π) (na : ∀ i, Diagonal.Nonabelian (T i)) (X : Type u)
    extends Tags D X where
  owner : X → I
  land : ∀ (i : I) (a : H), owner (toTags.tag i a) = D.move na a i

end QIso.FibreNode

