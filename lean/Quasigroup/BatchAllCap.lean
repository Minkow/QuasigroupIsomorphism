import Quasigroup.BatchAllFamily

/-! The target is not assumed to meet the source size bound. Count the selected target roots first. An oversized target list certifies rejection, even before a common parameter is found. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot
variable [Fintype α] (U : Family.Base V G) (M N : Side α D)
    (i j : V.Names) (a : BatchWalk.Access G n c ε) (m : BatchWalk.Room α n)

def sized (V : Family P) (M : Side α D) (k : ℕ) :=
  ∀ i, (M.tab.gen (part V i)).ncard ≤ 2^k*V.H.S.card

omit [Fintype α] in
theorem source (t : M.tab = P) (h : BatchSeed.Cap V k) : sized V M k := by
  intro x
  obtain ⟨b,rfl⟩ := Quotient.mk_surjective x
  rw [t,BatchRoot.part,BatchSeed.split,V.part_eq]
  exact h b

theorem cap_of_sized (t : sized V M k) : Cap V M k := by
  intro x
  have u := t x
  rw [BatchRoot.part,BatchSeed.split] at u
  exact (List.toFinset_card_of_nodup (valid V M x).distinct).trans_le
    ((valid V M x).bound (BatchSeed.listed V x) V.H.positive u).1

theorem paid_target (t : sized V M k) {g : G} (h : all U M N g) : sized V N k := by
  intro x
  obtain ⟨b,rfl⟩ := (U.names.ρ g).surjective x
  obtain ⟨e,v⟩ := h b
  obtain ⟨f,r,_,_⟩ := v.2.2
  rw [image U M N b _ v] at r
  rw [←r.bij.image_eq]
  exact (Set.ncard_image_le (Set.toFinite _)).trans (t b)

def guard (V : Family P) (N : Side α D) (k : ℕ) : Bool :=
  (Finset.univ : Finset V.Names).toList.all (fun i => decide ((roots V N i).card ≤ k))

theorem guard_iff : guard V N k = true ↔ Cap V N k := by
  simp [guard,Cap]

theorem too_large (t : sized V M k) (o : guard V N k ≠ true) (g : G) : ¬all U M N g :=
  fun h => o ((guard_iff N).mpr (cap_of_sized _ (paid_target U M N t h)))
end QIso.BatchAll

