import Quasigroup.Cocycle

/-! The actual permutation action on pairs (functional, value).
The transported functional is contragredient. The correction is
evaluated at the transported functional. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Gluing
open Module
universe u v w x y
variable {G : Type u} [Group G] {B : Type v} [Group B]
    {k : Type w} [Field k] {D : Type x} [AddCommGroup D] [Module k D]
    [DistribMulAction G D] [SMulCommClass G k D]
    {E : Type y} [AddCommGroup E] [Module k E]

namespace Patch

def dual (g : G) (l : Dual k D) : Dual k D where
  toFun y := l (g⁻¹ • y)
  map_add' x y := by rw [smul_add,map_add]
  map_smul' r x := by rw [smul_comm g⁻¹ r,map_smul]; rfl

theorem dual_apply (g : G) (l : Dual k D) (x : D) : dual g l x = l (g⁻¹ • x) := rfl

theorem dual_one (l : Dual k D) : dual (1 : G) l = l := by
  ext x
  rw [dual_apply,inv_one,one_smul]

theorem dual_mul (g h : G) (l : Dual k D) : dual (g*h) l = dual g (dual h l) := by
  ext x
  rw [dual_apply,dual_apply,dual_apply,mul_inv_rev,mul_smul]

theorem evaluate (g : G) (l : Dual k D) (x : D) : dual g l (g • x) = l x := by
  rw [dual_apply,inv_smul_smul]

variable (P : Patch G D)

def step (g : G) (v : Dual k D × k) : Dual k D × k :=
  (dual g v.1,v.2 + dual g v.1 (P.error g))

theorem step_id (v : Dual k D × k) : P.step 1 v = v := by
  simp [step,dual_one]

theorem step_mul (g h : G) (v : Dual k D × k) : P.step (g*h) v = P.step g (P.step h v) := by
  simp only [step,dual_mul,P.cocycle,map_add,evaluate]
  exact Prod.ext rfl (by dsimp; abel)

def perm : G →* Equiv.Perm (Dual k D × k) where
  toFun g := {
    toFun := P.step g
    invFun := P.step g⁻¹
    left_inv := fun x => by rw [← P.step_mul,inv_mul_cancel,P.step_id]
    right_inv := fun x => by rw [← P.step_mul,mul_inv_cancel,P.step_id] }
  map_one' := Equiv.ext P.step_id
  map_mul' g h := Equiv.ext (P.step_mul g h)

def graph (Y : Set (Dual k D)) (v : D) := {q : Dual k D × k | q.1 ∈ Y ∧ q.2 = q.1 v}

def defect (g : G) (v w : D) := P.error g + g • v - w

theorem entry (g : G) (v w : D) (l : Dual k D) :
    (P.step g (l,l v)).2 = dual g l w ↔ dual g l (P.defect g v w) = 0 := by
  change l v + dual g l (P.error g) = _ ↔ _
  rw [defect,map_sub,map_add,evaluate,sub_eq_zero,add_comm]

theorem graph_test {Y U : Set (Dual k D)} (g : G) (v w : D) (onto : dual g '' Y = U) :
    P.perm g '' graph Y v = graph U w ↔ ∀ l ∈ U, l (P.defect g v w) = 0 := by
  constructor
  · intro h l hl
    obtain ⟨x,hx,rfl⟩ := (show l ∈ dual g '' Y by rw [onto]; exact hl)
    have a : P.perm g (x,x v) ∈ graph U w := h ▸ Set.mem_image_of_mem _ (show
      (x,x v) ∈ graph Y v from ⟨hx,rfl⟩)
    exact (P.entry g v w x).mp a.2
  intro h
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x,t⟩,⟨hx,e⟩,rfl⟩
    change t = x v at e
    subst t
    have a : dual g x ∈ U := onto ▸ Set.mem_image_of_mem _ hx
    exact ⟨a,(P.entry g v w x).mpr (h _ a)⟩
  rintro ⟨l,t⟩ ⟨hl,ht⟩
  change l ∈ U at hl
  change t = l w at ht
  obtain ⟨x,hx,rfl⟩ := (show l ∈ dual g '' Y by rw [onto]; exact hl)
  exact ⟨(x,x v),⟨hx,rfl⟩,Prod.ext rfl (((P.entry g v w x).mpr (h _ hl)).trans ht.symm)⟩

end Patch
end QIso.Gluing
