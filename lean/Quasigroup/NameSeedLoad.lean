import Quasigroup.NameSeedRead
import Quasigroup.NameSeedGate

/-! The gate is empty exactly when the saved point coset is empty. A successful load retains the very list length of that coset. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameSeed
open Equiv Short Schreier Glue Geometry Outline NameLift NameRounds Carry Clifford
universe u v w t
variable {α β δ : Type u} [Fintype α] [Fintype β] [Fintype δ]
    {P : Table α} {Q : Table β} {M N : Table δ} {H H' : Stage M} {K K' : Stage N}
    {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 5100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 345000
open Follow
variable {V W : Type u} {A : Profile P V} {B : Profile Q W}
    (a : Place A H H') (b : Place B K K') (o : Sheet H K)

variable {I J G : Type u} [Group G] (D : Gate I J)

inductive Root (G : Type u) [Group G] (D : Gate I J) (m : ℕ)
  | no (h : ∀ x, x ∉ D.accepts)
  | yes (u : Source G D) (length : u.keys.length = m)

def count (o : Sheet H K) := ((o.data.out.map (fun r => r.2.length)).getD 0)

def load : Root (Perm δ) (a.gate b o) (count o) := by
  cases q : o.data.out with
  | none =>
    refine .no ?_
    rintro x ⟨f,⟨g,v,_⟩,_⟩
    simp [Raw,q] at v
  | some x =>
    let r : Range (Perm δ) := ⟨x.1,x.2⟩
    let u : Source (Perm δ) (a.gate b o) :=
      ⟨r,path a b o r q,covers a b o r q⟩
    refine .yes u ?_
    rw [u.length,count,q]
    rfl

theorem small :
    2^(count o) ≤ Nat.card (Perm δ) := by
  unfold count
  cases q : o.data.out with
  | none =>
    change 2^0 ≤ _
    rw [pow_zero]
    exact Nat.card_pos
  | some x =>
    have u := o.data.short x (Option.mem_def.mpr q)
    exact u.trans (Nat.card_le_card_of_injective _ (groupOf x.2).subtype_injective)

end QIso.NameSeed

