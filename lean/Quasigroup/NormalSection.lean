import Quasigroup.TranslationLayer

/-! Conjugation and the position action descend across a
normal section. The image action can have a further kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts.NormalSection
universe u w t s
variable {G : Type u} [Group G] (H N : Subgroup G) [H.Normal] [N.Normal]

abbrev Q := N ⧸ (H.subgroupOf N)
abbrev project := QuotientGroup.mk' (H.subgroupOf N)

def byConj (g : G) : Q H N →* Q H N :=
  QuotientGroup.map _ _ (MulAut.conjNormal g : MulAut N).toMonoidHom
    (fun n m => (inferInstance : H.Normal).conj_mem n.val m g)

theorem byConj_mk (g : G) (n : N) :
    byConj H N g (project H N n) = project H N (MulAut.conjNormal g n) := rfl

theorem byConj_one (x : Q H N) : byConj H N 1 x = x := by
  obtain ⟨n,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf N) x
  change byConj H N 1 (project H N n) = _
  rw [byConj_mk,map_one]
  rfl

theorem byConj_mul (g h : G) (x : Q H N) :
    byConj H N (g*h) x = byConj H N g (byConj H N h x) := by
  obtain ⟨n,rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf N) x
  change byConj H N (g*h) (project H N n) = byConj H N g (byConj H N h (project H N n))
  rw [byConj_mk,byConj_mk,byConj_mk,map_mul]
  rfl

def rho : G →* AddAut (Additive (Q H N)) where
  toFun g := MulEquiv.toAdditive {
    toFun := byConj H N g
    invFun := byConj H N g⁻¹
    left_inv x := by rw [←byConj_mul,inv_mul_cancel,byConj_one]
    right_inv x := by rw [←byConj_mul,mul_inv_cancel,byConj_one]
    map_mul' := map_mul _
  }
  map_one' := AddEquiv.ext fun a => byConj_one H N a.toMul
  map_mul' g h := AddEquiv.ext fun a => byConj_mul H N g h a.toMul

abbrev v (n : N) := Additive.ofMul (project H N n)

theorem equivariant (g : G) (n : N) :
    rho H N g (v H N n) = v H N (MulAut.conjNormal g n) := rfl

omit [N.Normal] in
theorem onto : Function.Surjective (v H N) := by
  intro a
  obtain ⟨n,e⟩ := QuotientGroup.mk'_surjective (H.subgroupOf N) a.toMul
  exact ⟨n,congrArg Additive.ofMul e⟩

def Kills (H : Subgroup G) (X : Type w) [MulAction G X] :=
  ∀ g ∈ H, ∀ x : X, g • x = x

variable {X : Type w} [MulAction G X] (k : Kills H X)

def perm : Q H N →* Equiv.Perm X :=
  QuotientGroup.lift _ ((MulAction.toPermHom G X).comp N.subtype) (fun n m =>
    MonoidHom.mem_ker.mpr (Equiv.ext (k n.val m)))

def translate : AddAction (Additive (Q H N)) X where
  vadd a x := perm H N k a.toMul x
  zero_vadd x := by
    change perm H N k 1 x = x
    rw [map_one]; rfl
  add_vadd a b x := by
    change perm H N k (a.toMul*b.toMul) x = _
    rw [map_mul]; rfl

omit [N.Normal] in
theorem action (n : N) (x : X) : letI := translate H N k
    v H N n +ᵥ x = n.val • x := rfl

end QIso.Shifts.NormalSection
