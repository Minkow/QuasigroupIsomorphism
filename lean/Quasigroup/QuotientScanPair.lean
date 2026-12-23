import Quasigroup.QuotientScanData

/-! Use a disjoint union of actions for a joint projection, adding the degrees and basis lengths. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
namespace Data
variable (A B : Data G)

def motion : MulAction (A.C × B.C) (A.X ⊕ B.X) where
  smul g := Sum.map (g.1 • ·) (g.2 • ·)
  one_smul x := by
    change Sum.map ((1:A.C) • ·) ((1:B.C) • ·) x = x
    cases x <;> simp
  mul_smul g h x := by
    change Sum.map ((g*h).1 • ·) ((g*h).2 • ·) x =
      Sum.map (g.1 • ·) (g.2 • ·) (Sum.map (h.1 • ·) (h.2 • ·) x)
    cases x <;> simp [mul_smul]

def pair : Data G where
  C := A.C × B.C
  view := A.view.prod B.view
  X := A.X ⊕ B.X
  move := motion A B
  fin := by
    letI := Fintype.ofFinite A.X
    letI := Fintype.ofFinite B.X
    exact inferInstanceAs (Finite (A.X ⊕ B.X))
  dec := by
    letI := A.dec
    letI := B.dec
    exact inferInstanceAs (DecidableEq (A.X ⊕ B.X))
  points := A.points.map Sum.inl ++ B.points.map Sum.inr
  base := by
    intro g _ h
    apply Prod.ext
    · exact A.base g.1 (mem_top _) fun x hx =>
        Sum.inl.inj (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))
    · exact B.base g.2 (mem_top _) fun x hx =>
        Sum.inr.inj (h _ (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)))

theorem intersection (g : G) :
    (pair A B).view g = 1 ↔ A.view g = 1 ∧ B.view g = 1 :=
  Prod.ext_iff

theorem lengths : (pair A B).points.length = A.points.length + B.points.length := by
  simp [pair]

theorem degrees : Nat.card (pair A B).X = Nat.card A.X + Nat.card B.X := by
  change Nat.card (A.X ⊕ B.X) = _
  letI := Fintype.ofFinite A.X
  letI := Fintype.ofFinite B.X
  rw [Nat.card_sum]
end Data

end QIso.QuotientScan

