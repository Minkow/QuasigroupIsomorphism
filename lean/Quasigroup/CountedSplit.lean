import Quasigroup.AffineSplit
import Quasigroup.SubgroupCalls
import Quasigroup.ShortAnswer

/-! Count tensor calls. A failed quotient incurs no call on the
invariant subspace. Each successful quotient supplies generators
for the next group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Gluing.Patch
open Glue Short Schreier
universe u v
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M] [DistribMulAction G M]
  (P : Patch G M) (w : M)

structure Counted (P : Patch G M) (w : M) (limit : ℕ) where
  reply : P.Solution w
  calls : ℕ
  within : calls ≤ limit

variable {a b : ℕ}

def single (h : 1 ≤ a) (answer : P.Solution w) : P.Counted w a :=
  ⟨answer,1,h⟩

def Counted.widen {P : Patch G M} {w : M} (z : P.Counted w a) (le : a ≤ b) :
    P.Counted w b := ⟨z.reply,z.calls,z.within.trans le⟩

variable {D : AddSubgroup M} (h : InvariantUnder G D)

abbrev Upper (a : ℕ) := letI := (P.bySpace h).act
  (P.bySpace h).descend.Counted ((QuotientAddGroup.mk' D) w) a

abbrev Lower (b : ℕ) := letI := P.subaction h
  ∀ (S : List (P.through h)), groupOf S = ⊤ → ∀ v, (P.restricted h).Counted v b

def countedSplit [Finite G] (top : P.Upper w h a) (bot : P.Lower h b) : P.Counted w (a+b) := by
  letI := (P.bySpace h).act
  letI := P.subaction h
  cases e : top.reply.val with
  | no =>
    refine ⟨⟨.no,Reply.rejected.mpr ?_⟩,top.calls,top.within.trans (Nat.le_add_right _ _)⟩
    rintro ⟨g,t⟩
    have x := ((P.bySpace h).answers (w := w) top.reply g).mpr
      (by rw [t,sub_self]; exact D.zero_mem)
    rw [e] at x
    exact x.elim
  | yes u T =>
    have success := (P.bySpace h).read (w := w) (a := top.reply) e
    have gen : Subgroup.closure T = P.through h :=
      Subgroup.ext (fun g => (P.bySpace h).source success g)
    have ok : P.error u - w ∈ D := (success u).mpr
      (mem_coset.mpr ⟨1,Subgroup.one_mem _,mul_one _⟩)
    let S := (P.through h).subtype ⁻¹' T
    let L := Short.subset S
    let low := bot L.choose (L.choose_spec.2.1.trans (subtype_generates (P.through h) gen))
      (P.subtarget h u w ok)
    exact ⟨⟨_,low.reply.property.send (P.through h).subtype u (P.reduce_target h u w ok)⟩,
      top.calls+low.calls,Nat.add_le_add top.within low.within⟩

theorem sum_bound {X : Type*} (L : List X) (c : X → ℕ) (p : ∀ x, c x ≤ b) :
    (L.map c).sum ≤ L.length * b := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (c x)]
    exact Nat.add_le_add ih (p _)

variable {H : Subgroup G} {S : List G} {t : ℕ} (R : Restriction H S t)

def Restriction.combineCalls (run : ∀ v, (P.on H).Counted v b) :
    P.Counted w (1+t*b) :=
  ⟨R.merge P w (fun v => (run v).reply),
    1+(R.reps.map fun g => (run (P.reset g w)).calls).sum,
    Nat.add_le_add_left ((sum_bound _ _ (fun _ => (run _).within)).trans
      (Nat.mul_le_mul_right b R.number)) 1⟩

end QIso.Gluing.Patch
