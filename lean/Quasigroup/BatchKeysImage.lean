import Quasigroup.BatchKeysKernel

/-! A self-comparison computes the image subgroup. The output representative need not be the identity, but its coset contains the identity. Hence the returned generators already generate the image. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchKeys
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot BatchAll
open BatchMove
variable [Fintype α] (U : Family.Base V G) (f : α → D) (i j : V.Names)
variable (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n) (d : Display U)
    (w : NameBoard.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
    (low : Cap V (original P f) k)

abbrev proj (G α : Type u) [Group G] := MonoidHom.fst G (Perm α)
def target := (U.single (paint P f)).map (proj G α)

include a m d in
theorem proj_iff (g : G) :
    BatchAll.all U (original P f) (original P f) g ↔ g ∈ target U f := by
  rw [all_iff U _ _ a m d g]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨(g,p),h,rfl⟩
  rintro ⟨⟨q,p⟩,h,e⟩
  change q = g at e
  subst g
  exact ⟨p,h⟩

structure Image (U : Family.Base V G) (f : α → D) (n : ℕ) where
  keys : List G
  exact : groupOf keys = target U f
  short : keys.length ≤ 6*costLog n^2

variable [Finite G] (order : Nat.card G ≤ 2^(6*costLog n*costLog n))
    (member : G → List G → Bool) (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)

def image (b : Result U (original P f) (original P f) n c ε) : Image U f n := by
  let s := Soluble.shrink member b.state
  have h (g : G) : g ∈ target U f ↔ Has s g :=
    (proj_iff U f a m d g).symm.trans ((b.ok g).trans (Soluble.shrink_eq ok _ _).symm)
  have one := (h 1).mp (target U f).one_mem
  cases e : s with
  | none =>
    rw [e] at one
    exact False.elim one
  | some z =>
    obtain ⟨x,L⟩ := z
    refine ⟨L,?_,?_⟩
    · rw [e] at one
      ext g
      rw [h g,e]
      simpa only [inv_one,one_mul] using (Records.change_rep x L one g).symm
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_two,←Nat.mul_assoc]
    exact (Soluble.short_reply ok b.state e).trans order

end QIso.BatchKeys

