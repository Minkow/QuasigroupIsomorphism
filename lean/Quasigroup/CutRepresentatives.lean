import Quasigroup.CutTests

/-! Keep the last occurrence of each live key. The scan uses a one-sided test whose behavior on omitted keys is completely unspecified. -/
set_option autoImplicit false
namespace QIso.Cut
universe u v w
variable {I : Type u} {Y : Type v} (d : I → Bool) (t : I → I → Bool)
  (f : I → Y) (z : Y)

def select : List I → List I
  | [] => []
  | i::s =>
    let r := select s
    if d i || r.any (t i) then r else i::r

structure Reps (s r : List I) (f : I → Y) (z : Y) : Prop where
  sub : r.Sublist s
  live : ∀ i ∈ r, f i ≠ z
  nodup : (r.map f).Nodup
  covers : ∀ i ∈ s, f i ≠ z → ∃ j ∈ r, f j = f i

theorem representatives (s : List I) (d0 : ∀ i, d i = true ↔ f i = z)
    (t0 : ∀ i, f i ≠ z → ∀ j, t i j = true ↔ f i = f j) :
    Reps s (select d t s) f z := by
  induction s with
  | nil => exact ⟨.slnil,by simp [select],by simp [select],by simp⟩
  | cons i s ih =>
    rw [select]
    by_cases h : d i = true ∨ (select d t s).any (t i) = true
    · rw [if_pos (Bool.or_eq_true _ _ |>.mpr h)]
      refine ⟨ih.sub.cons _,ih.live,ih.nodup,?_⟩
      intro j hj e
      rcases List.mem_cons.mp hj with rfl|p
      · have u := h.resolve_left (fun a => e ((d0 _).mp a))
        obtain ⟨k,hk,t⟩ := List.any_eq_true.mp u
        exact ⟨k,hk,((t0 _ e k).mp t).symm⟩
      exact ih.covers j p e
    rw [if_neg (fun e => h ((Bool.or_eq_true _ _).mp e))]
    have a : f i ≠ z := fun e => h (.inl ((d0 _).mpr e))
    refine ⟨ih.sub.cons₂ _,?_,?_,?_⟩
    · exact List.forall_mem_cons.mpr ⟨a,ih.live⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih.nodup⟩
      intro u
      obtain ⟨j,k,e⟩ := List.mem_map.mp u
      exact h (.inr (List.any_eq_true.mpr ⟨j,k,(t0 i a j).mpr e.symm⟩))
    intro j hj e
    rcases List.mem_cons.mp hj with rfl|p
    · exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨k,u,w⟩ := ih.covers j p e
    exact ⟨k,List.mem_cons_of_mem _ u,w⟩

end QIso.Cut

