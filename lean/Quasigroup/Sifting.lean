import Quasigroup.PositionTour

/-! One shared table of representatives. At each base point x, retain
only elements fixing x for the next level. The implicit identity is
always tried first. A failed sift returns the first missing residual. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] [DecidableEq X]
    {S T : List G} {H : Subgroup G} {U : List X} {x : X} {g r : G}

def below (x : X) (T : List G) : List G := T.filter (Position.fixes x)

def lookup (x : X) (T : List G) (g : G) :=
  ((1:G)::T).find? (fun t => decide (t • x = g • x))

def sift : List X → List G → G → Option G
  | [], _, _ => none
  | x::U, T, g =>
    match lookup x T g with
    | none => some g
    | some t => sift U (below x T) (t⁻¹*g)

def Base (H : Subgroup G) (U : List X) :=
  ∀ g ∈ H, (∀ x ∈ U, g • x = x) → g = 1

theorem below_mem : g ∈ below x T ↔ g ∈ T ∧ g • x = x := by
  simp [below,Position.fixes]

theorem below_group (le : groupOf T ≤ H) :
    groupOf (below x T) ≤ H ⊓ stabilizes x :=
  (Subgroup.closure_le _).mpr fun _ h =>
    ⟨le (Subgroup.subset_closure (below_mem.mp h).1),(below_mem.mp h).2⟩

omit [DecidableEq X] in
theorem Base.drop (b : Base H (x::U)) : Base (H ⊓ stabilizes x) U := by
  intro g m h
  refine b _ m.1 (fun y k => ?_)
  rcases List.mem_cons.mp k with rfl|a
  · exact m.2
  exact h _ a

omit [DecidableEq X] [MulAction G X] in
theorem entry (h : g ∈ (1:G)::T) : g ∈ groupOf T := by
  rcases List.mem_cons.mp h with rfl|a
  · exact Subgroup.one_mem _
  exact Subgroup.subset_closure a

theorem fixed (e : g • x = x) :
    sift (x::U) T g = sift U (below x T) g := by
  have l : lookup x T g = some 1 := by simp [lookup,e]
  simp [sift,l]

theorem found (h : lookup x T g = some r) : r ∈ (1:G)::T ∧ (r⁻¹*g) • x = x := by
  unfold lookup at h
  have p := List.find?_some h
  have e : r • x = g • x := of_decide_eq_true p
  exact ⟨List.mem_of_find?_eq_some h,by rw [mul_smul,←e,inv_smul_smul]⟩

theorem missed (h : lookup x T g = none) (t : G) (ht : t ∈ (1:G)::T) :
    t • x ≠ g • x :=
  fun e => List.find?_eq_none.mp h t ht (decide_eq_true e)

end QIso.Sims
