import Supplement.Index.BinaryColumn

/-!
# Affine coordinates on the moving orbit

An element preserving the covector acts on the free orbit by its
linear action followed by translation. Commuting elements therefore
satisfy an identity between the two translation parameters.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
open Recognition Isometry Submodule
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {f : Dual K V} {u : V}
variable [Finite K] (hi : 4 < finrank K V)
variable {X : Type w} (ρ : Special K V →* Equiv.Perm X) (two : Nat.card K = 2)
  [Finite X] (short : Nat.card X < 2*(2^(finrank K V - 1)-1))
variable {x : X} {a : LinearMap.ker f} (m : ρ (step (weaken hi) a) x ≠ x) {g r : Special K V}

include m two short in
theorem offset (h : Fixes f g) : ∃ b : LinearMap.ker f, ρ g x = ρ (step (weaken hi) b) x := by
  letI := action (weaken hi) ρ f
  have t : Active (LinearMap.ker f) (ρ g x) := by
    refine ⟨h.onKernel a,fun e => m ((ρ g).injective ((h.equivariant (weaken hi) ρ a x).trans e))⟩
  obtain ⟨b,e⟩ := single (double hi ρ two f) (short_kernel two short f) (x := x) ⟨a,m⟩ t
  exact ⟨b,e.symm⟩

omit [Finite X] in
theorem affine (h : Fixes f g) {b : LinearMap.ker f} (e : ρ g x = ρ (step (weaken hi) b) x)
    (c : LinearMap.ker f) :
    ρ g (ρ (step (weaken hi) c) x) = ρ (step (weaken hi) (h.onKernel c + b)) x := by
  rw [h.equivariant (weaken hi) ρ c x,e,step_add,map_mul]
  rfl

include m two short in
theorem offsets (h : Fixes f g) (k : Fixes f r) (t : Commute g r)
    {b c : LinearMap.ker f} (e : ρ g x = ρ (step (weaken hi) b) x) (j : ρ r x = ρ (step (weaken hi) c) x) :
    g.val c.val - c.val = r.val b.val - b.val := by
  letI := action (weaken hi) ρ f
  have w : ρ g (ρ r x) = ρ r (ρ g x) := DFunLike.congr_fun (t.map ρ).eq x
  have eq : h.onKernel c + b = k.onKernel b + c := by
    apply unique (double hi ρ two f) (short_kernel two short f) (x := x) ⟨a,m⟩
    change ρ (step (weaken hi) _) x = ρ (step (weaken hi) _) x
    rw [←affine hi ρ h e,←affine hi ρ k j,←e,←j,w]
  have s : g.val c.val + b.val = r.val b.val + c.val := congrArg Subtype.val eq
  rw [sub_eq_sub_iff_add_eq_add]
  exact s

end QIso.Supplement.Index.Linear

/-!
# Offsets of transvections in a hyperplane stabilizer

A covector separating the offset from the axis would produce a
commuting transvection with an independent axis. Three linear
constraints leave room for that axis in dimension at least five.
-/
namespace QIso.Supplement.Index.Linear
open Module
universe u v w
open Recognition Isometry Submodule
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]
  {f : Dual K V} {u : V}
variable [Finite K] (hi : 4 < finrank K V)
variable {X : Type w} (ρ : Special K V →* Equiv.Perm X) (two : Nat.card K = 2)
  [Finite X] (short : Nat.card X < 2*(2^(finrank K V - 1)-1))
variable {x : X} {a : LinearMap.ker f} (m : ρ (step (weaken hi) a) x ≠ x) {g r : Special K V}

omit [Finite K] in
include hi in
theorem spare (f l j : Dual K V) (u : V) :
    ∃ w : V, f w = 0 ∧ l w = 0 ∧ j w = 0 ∧ w ∉ (K ∙ u : Submodule K V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let L := f.prod (l.prod j)
  have size := L.finrank_range_add_finrank_ker
  have top := (LinearMap.range L).finrank_le
  rw [finrank_prod,finrank_prod,finrank_self] at top
  let B : Submodule K V := K ∙ u
  have low : finrank K B ≤ 1 := by
    by_cases z : u = 0
    · unfold B
      rw [z,Submodule.span_zero_singleton,finrank_bot]
      exact Nat.zero_le _
    exact (finrank_span_singleton z).le
  have d : finrank K (LinearMap.ker L ⊓ B : Submodule K V) < finrank K (LinearMap.ker L) := by
    have t : finrank K (LinearMap.ker L ⊓ B : Submodule K V) ≤ finrank K B := Submodule.finrank_mono inf_le_right
    omega
  obtain ⟨w,h,n⟩ := larger inf_le_left d
  have e : (f w,l w,j w) = (0,0,0) := LinearMap.mem_ker.mp h
  simp only [Prod.mk.injEq] at e
  exact ⟨w,e.1,e.2.1,e.2.2,fun b => n ⟨h,b⟩⟩

theorem normal_step {l : Dual K V} {v : LinearMap.ker l} (t : f v.val = 0) :
    Fixes f (step (weaken hi) v) := by
  intro y
  rw [step_apply,map_add,map_smul,t,smul_zero,add_zero]

theorem steps_commute {l j : Dual K V} {v : LinearMap.ker l} {w : LinearMap.ker j}
    (b : l w.val = 0) (c : j v.val = 0) : Commute (step (weaken hi) v) (step (weaken hi) w) := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro y
  change (step (weaken hi) v).val ((step (weaken hi) w).val y) = (step (weaken hi) w).val ((step (weaken hi) v).val y)
  rw [step_apply,step_apply,step_apply,step_apply,map_add,map_smul,b,smul_zero,add_zero,
    map_add,map_smul,c,smul_zero,add_zero]
  abel

include m two short in
theorem axis_offset {l : Dual K V} (t : l a.val = 0)
    {b : LinearMap.ker f} (e : ρ (step (weaken hi) (f := l) ⟨a.val,t⟩) x = ρ (step (weaken hi) b) x) :
    b.val ∈ (K ∙ a.val : Submodule K V) := by
  by_contra n
  obtain ⟨j,q,jb⟩ := functional n
  obtain ⟨w,fw,lw,jw,nw⟩ := spare hi f l j a.val
  let v : LinearMap.ker l := ⟨a.val,t⟩
  let y : LinearMap.ker j := ⟨w,jw⟩
  have h := normal_step hi (v := v) (f := f) a.property
  have k := normal_step hi (v := y) (f := f) fw
  have p := steps_commute hi (v := v) (w := y) lw (q a.val (mem_span_singleton_self _))
  obtain ⟨c,s⟩ := offset hi ρ two short m k
  have d := offsets hi ρ two short m h k p e s
  rw [step_apply,step_apply,jb,one_smul,add_sub_cancel_left,add_sub_cancel_left] at d
  exact nw (mem_span_singleton.mpr ⟨l c.val,d⟩)

end QIso.Supplement.Index.Linear
