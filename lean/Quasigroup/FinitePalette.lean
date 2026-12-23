import Quasigroup.LayerBoard
import Quasigroup.OrderedScan

/-! Restrict the count vectors to colors occurring on either side.
No equality test on an infinite function space is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
open Short Schreier Glue
universe u v w s
variable {G : Type u} [Group G]

namespace Board
variable {H N : Subgroup G} {b : Board G} {e : ℕ}

variable (b : Board G)

abbrev Colors := {j : ℕ // j ∈ palette b.source b.target}
def left (x : b.X) : b.Colors := ⟨_,source_mem b.source b.target x⟩
def right (x : b.X) : b.Colors := ⟨_,target_mem b.source b.target x⟩

theorem pair (g : G) : (∀ x, b.left x = b.right (g • x)) ↔ b.Match g :=
  forall_congr' fun _ => Subtype.ext_iff

def allColors : List b.Colors := (palette b.source b.target).attach

theorem listed (z : b.Colors) : z ∈ b.allColors := by simp [allColors]

theorem palette_size : b.allColors.length = 2*b.degree := by
  simp [allColors,palette,degree,two_mul,Nat.card_eq_fintype_card]

def residues (n : ℕ) := (List.range n).map fun j : ℕ => (j : ZMod n)

theorem residues_all {n : ℕ} [NeZero n] (x : ZMod n) : x ∈ residues n :=
  List.mem_map.mpr ⟨x.val,List.mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val x⟩

def code (n : ℕ) [NeZero n] : Code (ZMod n) (b.Colors → ℤ) :=
  Code.vector (residues n) residues_all b.allColors b.listed

end Board
end QIso.Shifts
