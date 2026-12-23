import Quasigroup.DescentReply

/-! The elementary abelian image of the kernel. The kernel group
itself can be nonabelian. All corrections here multiply on the left. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue
universe u v w r
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  {B : Type w} [Group B] (P : Patch G M) {π : G →* B}

structure Quiet (π : G →* B) (M : Type v) [AddCommGroup M] [DistribMulAction G M] : Prop where
  onto : Function.Surjective π
  fixes : ∀ n ∈ π.ker, ∀ x : M, n • x = x

def on (N : Subgroup G) : Patch N M :=
  fromFunction (fun n : N => P.error n.val) (fun x y => P.cocycle x.val y.val)

theorem on_value {N : Subgroup G} (n : N) : (P.on N).error n = P.error n.val :=
  fromFunction_value _ _ _


namespace Quiet
variable (q : Quiet π M)

include q

theorem add {n : G} (h : n ∈ π.ker) (g : G) :
    P.error (n*g) = P.error n + P.error g := by rw [P.cocycle,q.fixes n h]

theorem neg {n : G} (h : n ∈ π.ker) :
    P.error n⁻¹ = -P.error n := by rw [P.inverse,q.fixes n⁻¹ (π.ker.inv_mem h)]

theorem conjugate {n : G} (h : n ∈ π.ker) (g : G) :
    P.error (g*n*g⁻¹) = g • P.error n := by
  rw [mul_assoc,P.cocycle,q.add P h,smul_add,P.inverse,smul_neg,smul_inv_smul]
  abel

def image : AddSubgroup M where
  carrier := {y | ∃ n ∈ π.ker, P.error n = y}
  zero_mem' := ⟨1,π.ker.one_mem,P.identity⟩
  add_mem' := by
    rintro _ _ ⟨n,hn,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨_,π.ker.mul_mem hn hm,q.add P hn m⟩
  neg_mem' := by
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨_,π.ker.inv_mem hn,q.neg P hn⟩

theorem stable : InvariantUnder G (q.image P) := by
  rintro g _ ⟨n,hn,rfl⟩
  refine ⟨g*n*g⁻¹,?_,q.conjugate P hn g⟩
  rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hn,mul_one,mul_inv_cancel]

theorem reduce : P.Reduction π (q.image P) :=
  ⟨q.onto,q.stable P,fun n hn v => by rw [q.fixes n hn,sub_self]; exact (q.image P).zero_mem,
    fun n hn => ⟨n,hn,rfl⟩⟩

abbrev Section := ∀ y : q.image P, {n : π.ker // P.error n.val = y.val}

def anySection : q.Section P := fun y =>
  let h : ∃ n ∈ π.ker, P.error n = y.val := y.property
  ⟨⟨h.choose,h.choose_spec.1⟩,h.choose_spec.2⟩

def correct (f : q.Section P) (g : G) (w : M) (h : P.error g - w ∈ q.image P) : G :=
  (f ⟨w - P.error g,by simpa only [neg_sub] using (q.image P).neg_mem h⟩).val.val * g

theorem projects (f : q.Section P) (g : G) (w : M) (h : P.error g - w ∈ q.image P) :
    π (q.correct P f g w h) = π g := by
  unfold correct
  rw [map_mul,MonoidHom.mem_ker.mp (f _).val.property,one_mul]

theorem hits (f : q.Section P) (g : G) (w : M) (h : P.error g - w ∈ q.image P) :
    P.error (q.correct P f g w h) = w := by
  unfold correct
  rw [q.add P (f _).val.property,(f _).property]
  exact sub_add_cancel _ _

theorem exactImage (b : B) :
    b ∈ P.homogeneous.map π ↔ P.error ((q.reduce P).raise b) ∈ q.image P := by
  let g := (q.reduce P).raise b
  have proj : π g = b := (q.reduce P).lifts b
  constructor
  · rintro ⟨x,hx,h⟩
    have e : P.error x = 0 := hx
    refine ⟨_,same_lift (proj.trans h.symm),?_⟩
    rw [P.cocycle,P.inverse,e,smul_zero,neg_zero,smul_zero,add_zero]
  intro h
  have ok : P.error g - 0 ∈ q.image P := by rw [sub_zero]; exact h
  exact ⟨_,q.hits P (q.anySection P) g 0 ok,
    (q.projects P (q.anySection P) g 0 ok).trans proj⟩

end Quiet
end QIso.Gluing.Patch
