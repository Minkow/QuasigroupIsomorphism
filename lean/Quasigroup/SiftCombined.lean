import Quasigroup.LiftAnswer
import Quasigroup.SiftAlign
import Quasigroup.SiftCost

/-! Put the base of the projected action first, followed by
a base of the faithful action of the original group. The second
list makes sifting exact even on the kernel. -/
set_option autoImplicit false
namespace QIso.Sims
open Short Schreier Glue
universe u v w z
variable {G : Type u} [Group G] {C : Type v} [Group C] {S : List G}
  {f : G →* C}

variable {X : Type w} {Y : Type z} [MulAction C X] [MulAction G Y]
    (π : G →* C) (U : List X) (V : List Y)

def joined (X : Type w) (Y : Type z) [MulAction C X] [MulAction G Y] :
    MulAction G (X ⊕ Y) where
  smul g := Sum.map (π g • ·) (g • ·)
  one_smul := by
    intro a
    change Sum.map (π 1 • ·) ((1:G) • ·) a = a
    cases a <;> simp
  mul_smul := by
    intro a b t
    change Sum.map (π (a*b) • ·) ((a*b) • ·) t =
      Sum.map (π a • ·) (a • ·) (Sum.map (π b • ·) (b • ·) t)
    cases t <;> simp [mul_smul]

theorem joint_base (base : Base (⊤ : Subgroup G) V) :
    letI := joined π X Y
    Base (⊤ : Subgroup G) (U.map Sum.inl ++ V.map Sum.inr) := by
  letI := joined π X Y
  intro g m h
  apply base g m
  intro y hy
  exact Sum.inr.inj (h (Sum.inr y) (List.mem_append_right _ (List.mem_map.mpr ⟨_,hy,rfl⟩)))

def requested (Y : Type z) (c : C) (X : Type w) [MulAction C X] : X ⊕ Y → X ⊕ Y :=
  Sum.map (c • ·) id

theorem reconstruct (Y : Type z) [MulAction G Y] (base : Base (⊤ : Subgroup C) U)
    (g : G) (c : C) :
    letI := joined π X Y
    (∀ x ∈ U.map (Sum.inl (β := Y)), g • x = requested Y c X x) ↔ π g = c := by
  letI := joined π X Y
  constructor
  · intro h
    apply inv_mul_eq_one.mp
    apply base _ (Subgroup.mem_top _)
    intro x hx
    have eq : π g • x = c • x :=
      Sum.inl.inj (h _ (List.mem_map.mpr ⟨_,hx,rfl⟩))
    rw [mul_smul,←eq,inv_smul_smul]
  intro m t k
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp k
  exact congrArg (fun a : C => Sum.inl (β := Y) (a • x)) m

theorem kernel_test (Y : Type z) [MulAction G Y] (base : Base (⊤ : Subgroup C) U) (g : G) :
    letI := joined π X Y
    (∀ x ∈ U.map (Sum.inl (β := Y)), g • x = x) ↔ g ∈ π.ker := by
  letI := joined π X Y
  have k : requested Y (1:C) X = id := by
    funext x
    cases x <;> simp [requested]
  simpa only [k,id_eq] using reconstruct π U Y base g 1

end QIso.Sims
