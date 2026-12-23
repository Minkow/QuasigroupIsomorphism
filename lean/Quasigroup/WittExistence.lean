import Quasigroup.WittTriple
import Quasigroup.WittDiagonal
import Quasigroup.WittSquares

/-! Dimension five suffices over any finite field. Solve a single diagonal equation over the fixed field, which handles twisted pairings and the extra quadratic condition at once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Model
variable (O : Model K X)

variable [Finite K]

theorem cancel {x y : X} (z : X) (u : O.N x ≠ 0) (v : O.N y ≠ 0) :
    ∃ a b : K, O.s.σ a = a ∧ O.s.σ b = b ∧ a*a*O.N x + b*b*O.N y + O.N z = 0 := by
  let F := O.s.σ.toRingHom.eqLocusField (RingHom.id K)
  let t : F := ⟨O.N y / O.N x,O.ratio y x⟩
  let c : F := ⟨O.N z / O.N x,O.ratio z x⟩
  have nt : t ≠ 0 := fun h => div_ne_zero v u (congrArg Subtype.val h)
  obtain ⟨a,b,e⟩ := squares one_ne_zero nt c
  refine ⟨a,b,a.property,b.property,?_⟩
  rw [mul_one] at e
  have l := congrArg (fun w : F => w.val * O.N x) e
  simp only [Subfield.coe_add,Subfield.coe_mul,Subfield.coe_zero,add_mul,zero_mul] at l
  change a.val*a.val*O.N x + b.val*b.val*(O.N y / O.N x)*O.N x +
    O.N z / O.N x * O.N x = 0 at l
  rwa [mul_assoc (b.val*b.val),div_mul_cancel₀ _ u,div_mul_cancel₀ _ u] at l

variable [FiniteDimensional K X]

theorem null (d : 5 ≤ finrank K X) : ∃ w : X, w ≠ 0 ∧ O.N w = 0 := by
  obtain ⟨x,y,z,hx,hy,xy,xz,yz,s⟩ := O.triple d
  by_cases u : O.N x = 0
  · exact ⟨x,hx,u⟩
  by_cases v : O.N y = 0
  · exact ⟨y,hy,v⟩
  obtain ⟨a,b,e,f,l⟩ := O.cancel z u v
  exact ⟨_,s a b,(O.join xy xz yz e f).trans l⟩

theorem pair (d : 5 ≤ finrank K X) : Nonempty (Pair O) := by
  obtain ⟨x,hx,t⟩ := O.null d
  obtain ⟨b,q⟩ := O.vanishes t
  obtain ⟨y,l⟩ := O.unit hx
  obtain ⟨a,f,g,r⟩ := O.adjust b q l
  exact ⟨⟨x,_,b,g,f,q,r⟩⟩

end Model

end QIso.Polar

