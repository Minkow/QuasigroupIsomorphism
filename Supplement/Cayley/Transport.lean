import Supplement.Cayley.Readback
import Supplement.Cayley.Colors

/-!
# Reading a colored table coset as a coset of group isomorphisms
-/
set_option autoImplicit false
namespace QIso.Supplement.Cayley
open Equiv Short Schreier Colors
universe u v w t
variable {G : Type u} {H : Type v} [Group G] [Group H] {n : ℕ}
  (e : G ≃ Fin n) (d : H ≃ Fin n) {I : Type w} (r : I → ℕ) {C : I → Type t}
  (f : Data G r C) (h : Data H r C)
  {s : State (Perm (Fin n))} {k : ℕ}
  (out : Colors.Specification r (relabel e r f) (relabel d r h)
    (Stack.target (table e) (table d)) (Equiv.refl _) s k)

include out

theorem color_safe : Safe e d s := by
  intro p L t
  have y := out.2.1 p L t
  exact ⟨y.1.1,y.2.1.le.trans inf_le_left⟩

theorem transported :
    Specification e d s (color_safe e d r f h out) (Agree r f h) (fixing r f) k := by
  refine converted _ _ _ _ _ _ _ (out.1.trans (not_congr (exists_colored_iff e d r f h))) ?_
  intro p L i
  obtain ⟨⟨iso,c⟩,gen,coset,size⟩ := out.2.1 p L i
  refine ⟨(decode_iff e d r f h p iso).mp c,?_,?_,size⟩
  · exact (generated _ _ _).symm.trans (generated_colored e r f L gen)
  intro g
  rw [coset]
  exact ⟨fun u => ⟨encode_iso e d g,(agree_iff e d r f h g).mpr u⟩,
    fun u => (agree_iff e d r f h g).mp u.2⟩

end QIso.Supplement.Cayley
