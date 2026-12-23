import Quasigroup.DetectionPass

/-! It suffices to find group-algebra representatives on two additive
spanning sets. The remaining operators then descend by linearity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

variable {R : Section G X M} {F : A →+ B →+ End X}

def valid (R : Section G X M) : AddSubgroup (End X) where
  carrier := {f | Pass R f}
  zero_mem' := Pass.zero R
  add_mem' := Pass.add
  neg_mem' h := by simpa only [zero_sub] using (Pass.zero R).sub h

theorem extend {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {S : Set A} (full : AddSubgroup.closure S = ⊤) (U : AddSubgroup B)
    (f : A →+ B) (h : ∀ a ∈ S, f a ∈ U) (a : A) : f a ∈ U := by
  have inc : AddSubgroup.closure S ≤ U.comap f := (AddSubgroup.closure_le _).mpr (fun x m => h x m)
  rw [full] at inc
  exact inc (AddSubgroup.mem_top a)

theorem extend_pair {S : Set A} {T : Set B} (s : AddSubgroup.closure S = ⊤)
    (t : AddSubgroup.closure T = ⊤) (on : ∀ a ∈ S, ∀ b ∈ T, Pass R (F a b)) :
    ∀ a b, Pass R (F a b) := by
  intro a b
  let e : (B →+ End X) →+ End X := AddMonoidHom.eval b
  refine extend s (valid R) (e.comp F) ?_ a
  intro x m
  exact extend t (valid R) (F x) (on x m) b

theorem read_add {f g h : End X} (i : Pass R f) (j : Pass R g) (k : Pass R h)
    (e : h = f + g) : k.down = i.down + j.down := by
  subst h
  exact i.down_add j

variable (ok : ∀ a b, Pass R (F a b))

def descend : A →+ B →+ End M :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (ok a b).down) (by
    intro x y
    exact read_add _ _ _ (map_add (F a) x y))) (by
    intro x y
    apply AddMonoidHom.ext
    intro b
    exact read_add _ _ _ (DFunLike.congr_fun (map_add F x y) b))

theorem descends (a : A) (b : B) {x : X} {m : M} (h : R.rel x m) :
    R.rel (F a b x) (descend ok a b m) := (ok a b).descends h

theorem param_action {a a' : A} {b b' : B} (g : G)
    (cov : ∀ x : X, F a' b' (g • x) = F a b x) (m : M) :
    descend ok a' b' (g • m) = descend ok a b m := by
  obtain ⟨x,l⟩ := R.onto m
  have k := descends ok a' b' (R.equiv g l)
  rw [cov] at k
  exact R.unique k (descends ok a b l)

end QIso.Detection
