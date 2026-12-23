import Quasigroup.VectorModelBoard
import Quasigroup.ProductQuotient
import Quasigroup.TerminalBoard

/-! Lift one coordinate using the stored residual generators. A section need not be a homomorphism. Only its group of values and its right inverse property are required. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

structure Section (D : Subgroup G) (π : G →* C) (back : C → G) : Prop where
  inside : ∀ c, back c ∈ D
  image : ∀ c, π (back c) = c

omit [D.Normal] in
theorem by_table {L : Sims.Lifter G C} (h : Sims.Exact L π T)
    (gen : groupOf T = D) (full : D.map π = ⊤) : Section D π L.back := by
  have a (c : C) : L.back c ∈ D ∧ π (L.back c) = c := by
    have e := h.lift c (by rw [gen,full]; exact Subgroup.mem_top _)
    rwa [gen] at e
  exact ⟨fun c => (a c).1,fun c => (a c).2⟩

namespace Section
variable (p : Section D π back)

omit [D.Normal] in
include p in
theorem onto : D.map π = ⊤ := top_unique fun c _ => ⟨back c,p.inside c,p.image c⟩

def lift (π : G →* C) (back : C → G) (c : C) (g : G) := g * back ((π g)⁻¹*c)

include p in
theorem lifted (c : C) (g : G) : paired π D (lift π back c g) =
    (QuotientGroup.mk g,c) := by
  apply Prod.ext
  · change QuotientGroup.mk' D (g * _) = QuotientGroup.mk' D g
    have a : QuotientGroup.mk' D (back ((π g)⁻¹*c)) = 1 := (QuotientGroup.eq_one_iff _).mpr (p.inside _)
    rw [map_mul,a,mul_one]
  · change π (g * _) = c
    rw [map_mul,p.image,mul_inv_cancel_left]

end Section

end QIso.TerminalScan

