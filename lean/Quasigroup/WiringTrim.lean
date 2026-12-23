import Quasigroup.WiringSize
import Quasigroup.LiftGroup

/-! Compress on the original product of spaces. The resulting list length uses the total logarithmic size before any repetition. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Wiring
open Plot Palette Finset Carry Glue
universe u v w z t
variable {I : Type v} (A : I → Axis.{u}) {Z : Type w} {J : Type z}
  {d T W a n : ℕ} {η ζ : ℝ}
open Short Schreier
variable [Fintype I]

theorem finite : Finite (Changes A) := Finite.of_injective _ (bijective A).1

def member (e : Changes A) (L : List (Changes A)) :=
  Move.member (layout A) (map A e) (L.map (map A))

theorem member_iff (e : Changes A) (L : List (Changes A)) :
    member A e L = true ↔ e ∈ groupOf L := by
  rw [member,Move.member_ok,Sims.project]
  exact ⟨fun ⟨g,h,a⟩ => (bijective A).1 a ▸ h, fun h => ⟨e,h,rfl⟩⟩

def listing : Reply (Changes A) → State (Changes A)
  | .no => none
  | .yes e S =>
    letI := finite A
    some (e,(Set.toFinite S).toFinset.toList)

theorem listed (r : Reply (Changes A)) : reply (listing A r) = r := by
  letI := finite A
  cases r with
  | no => rfl
  | yes e S =>
    have h : {g | g ∈ (Set.toFinite S).toFinset.toList} = S := by ext; simp
    exact congrArg (Reply.yes e) h

def trim (r : Reply (Changes A)) := Soluble.shrink (member A) (listing A r)

theorem trim_ok (r : Reply (Changes A)) (g : Changes A) :
    (reply (trim A r)).denotes g ↔ r.denotes g := by
  rw [trim,Soluble.shrink_eq (member_iff A),listed]

theorem short (s : State (Changes A)) {e : Changes A} {L : List (Changes A)}
    (size : Nat.card (Tuple A) ≤ 2^d) (h : Soluble.shrink (member A) s = some (e,L)) :
    L.length ≤ d^2 := by
  letI := finite A
  rw [pow_two]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Soluble.short_reply (member_iff A) s h).trans (Copies.group_size A size))

end QIso.Wiring

