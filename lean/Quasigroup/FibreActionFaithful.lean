import Quasigroup.FibreActionDetect

/-! Combine the original base action with the orbit action. The kernel is exactly the product layer being removed, independent of the order of the full lifting group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable {I : Type u} {K : I → Type u} [∀ i, Group (K i)]
    {p : H →* G} (D : Extension K p) (B : Board H)

variable (A : Board G)
    (a : A.Based) (b : Detects D B)

include a b in
theorem joint : (A.join B p).Based := by
  intro g h
  obtain ⟨e,t⟩ := (A.fixes B p g).mp h
  obtain ⟨x,rfl⟩ := (D.fiber _).mp (a _ e)
  have r : x = 1 := by
    funext i
    obtain ⟨y,z⟩ := b i
    exact (z x).mp (Equiv.congr_fun t y)
  rw [r,map_one]

variable [D.denominator.Normal]

def view : H →* Perm A.X × Perm (Classes B D.denominator) :=
  (A.act.comp p).prod (down B D.denominator)

include a b in
theorem kernel : (view D B A).ker = D.denominator := by
  ext g
  rw [MonoidHom.mem_ker]
  change (A.act (p g), (down B D.denominator) g) = ((1 : Perm A.X), 1) ↔ _
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨e,t⟩
    obtain ⟨x,rfl⟩ := (D.fiber _).mp (a _ e)
    rw [D.denom_iff,Extension.killed]
    intro i
    obtain ⟨y,d⟩ := b i
    exact (quotient_read d x).mp (Equiv.congr_fun t _)
  intro h
  exact ⟨by rw [MonoidHom.mem_ker.mp (D.inside h),map_one],killed B _ h⟩

end QIso.FibreAction

