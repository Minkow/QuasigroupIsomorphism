import Supplement.FullDegree.Levels
import Supplement.FullDegree.Factor
import Supplement.Recognition.Frames

/-!
# Moving a parameter while fixing the hyperbolic plane

An isometry matching the two level vectors can be replaced by
a derived isometry agreeing on one ordered triple. The fixed pair
bounds the radical even when four vectors must be constrained.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.FullDegree
open Module Submodule Recognition Isometry PolarPair
open Polar hiding step
universe v w u
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {O : Model K V}

variable (P : Pair O)
local notation "R" => P.part.rest

theorem off {z : R} (n : z ≠ 0) : z.val ∉ plane K P.u P.v := by
  intro m
  obtain ⟨a,b,e⟩ := coords m
  have k : P.put (a,b) = z.val := e
  have r := P.back (a,b)
  rw [k,P.coords,left P,right P,mul_zero] at r
  apply n
  apply Subtype.ext
  rw [← k,←r]
  change (0 : K) • P.u + (0 : K) • P.v = 0
  rw [zero_smul,zero_smul,zero_add]

theorem stay {g : Derived O} (a : g.val P.u = P.u) (b : g.val P.v = P.v) (v : R) :
    g.val v.val ∈ P.part.rest := by
  apply (P.part.orth _).mpr
  intro d
  have e := inside O g.property
  have l : O.B P.u (g.val v.val) = 0 := by rw [←a,e.1,left P]
  have k : O.B P.v (g.val v.val) = 0 := by rw [←b,e.1,right P]
  change O.B (d.1 • P.u + d.2 • P.v) (g.val v.val) = 0
  rw [O.B.add_left,O.B.scale_left,O.B.scale_left,l,k,mul_zero,mul_zero,zero_add]

theorem conjugate {g k : Derived O} (a : g.val P.u = P.u) (b : g.val P.v = P.v)
    {z : R} (m : Param P k z) : Param P (g*k*g⁻¹) ⟨g.val z.val,stay P a b z⟩ := by
  obtain ⟨c,s⟩ := m
  have e := s.conj (inside O g.property)
  rw [a] at e
  exact ⟨c,e⟩

theorem reach [Finite V] [Finite K] (hi : 9 ≤ finrank K V) {y : R} (n : y ≠ 0)
    (z : Level P.residual y) :
    ∃ g : Derived O, g.val P.u = P.u ∧ g.val P.v = P.v ∧ g.val z.val.val = y.val := by
  have m (x : R) : x.val ∈ perp O.B (plane K P.u P.v) :=
    perp_plane (O.B.flip_zero (left P x)) (O.B.flip_zero (right P x))
  have room (U : Submodule K V) (l : plane K P.u P.v ≤ U)
      (d : finrank K U ≤ finrank K (plane K P.u P.v) + 2) :
      ∃ A : Pair O, A.u ∈ perp O.B U ∧ A.v ∈ perp O.B U := by
    have a : P.v ∈ U := l (Submodule.mem_sup_right (mem_span_singleton_self P.v))
    have b : P.u ∈ U := l (Submodule.mem_sup_left (mem_span_singleton_self P.u))
    have r := radical_bound O.B U a b P.vv (by rw [P.vu]; exact one_ne_zero)
    have k := plane_size K P.u P.v
    exact spare_of_radical O U (by omega)
  obtain ⟨g,tg,f,e⟩ := match_spare O room (off P z.property.1)
    (off P n) z.property.2.1.symm z.property.2.2.symm
    (fun w h => (m _ _ h).trans (m _ _ h).symm)
  obtain ⟨a,t,l,k⟩ := mimic_steps O hi tg P.u P.v z.val.val
  exact ⟨a,t.trans (f _ (Submodule.mem_sup_left (mem_span_singleton_self P.u))),
    l.trans (f _ (Submodule.mem_sup_right (mem_span_singleton_self P.v))),k.trans e⟩

end QIso.Supplement.FullDegree
