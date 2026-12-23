import Supplement.Grids.Tests

/-!
# A single row or column

The invariant says that the unread values are distinct, in range and
still unmarked. A step pays for fetching and checking a value, for the
marker test if in range, and for the marker update if new. Initialization
pays one unit per marker. The charge is a count of these operations.
-/
set_option autoImplicit false
namespace QIso.Supplement.Grids
open Test
variable {n : ℕ}

def Fresh (seen : Vector Bool n) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, ∃ h : x < n, seen[x] = false

theorem unmark {x : ℕ} {seen : Vector Bool n} {xs : List ℕ} (h : x < n)
    (t : seen[x] = false) :
    Fresh (seen.set x true h) xs ↔ Fresh seen (x :: xs) := by
  rw [Fresh,Fresh,List.nodup_cons,List.forall_mem_cons]
  constructor
  · rintro ⟨a,b⟩
    have u : x ∉ xs := by
      intro hx
      obtain ⟨_,e⟩ := b x hx
      rw [Vector.getElem_set_self] at e
      contradiction
    refine ⟨⟨u,a⟩,⟨h,t⟩,fun y v => ?_⟩
    obtain ⟨p,e⟩ := b y v
    exact ⟨p,(Vector.getElem_set_ne h p (fun w => u (w.symm ▸ v))).symm.trans e⟩
  rintro ⟨⟨u,a⟩,_,b⟩
  refine ⟨a,fun y v => ?_⟩
  obtain ⟨p,e⟩ := b y v
  exact ⟨p,(Vector.getElem_set_ne h p (fun w => u (w.symm ▸ v))).trans e⟩

def mark (f : Fin n → ℕ) : List (Fin n) → Vector Bool n → Test
  | [], _ => ⟨true,0⟩
  | i :: is, seen =>
    let x := f i
    if h : x < n then
      if seen[x] then ⟨false,2⟩ else
        add 3 (mark f is (seen.set x true h))
    else ⟨false,1⟩

theorem mark_spec (f : Fin n → ℕ) (is : List (Fin n)) (seen : Vector Bool n) :
    Judges (mark f is seen) (Fresh seen (is.map f)) (3*is.length) := by
  induction is generalizing seen with
  | nil => simp only [mark,List.length_nil,Nat.mul_zero]; exact ⟨by simp [Fresh],le_rfl,fun _ => rfl⟩
  | cons i is ih =>
    rw [mark,List.map_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    split
    · rename_i h
      split
      · rename_i t
        refine ⟨iff_of_false (by simp) (fun p => ?_),by dsimp; omega,by simp⟩
        obtain ⟨_,e⟩ := p.2 (f i) List.mem_cons_self
        exact Bool.noConfusion (t.symm.trans e)
      rename_i t
      exact ((ih _).add 3).congr (unmark h (Bool.eq_false_iff.mpr t))
    rename_i h
    exact ⟨iff_of_false (by simp) (fun p => h (p.2 (f i) List.mem_cons_self).choose),
      by dsimp; omega,by simp⟩

def line (f : Fin n → ℕ) : Test :=
  add n (mark f (List.finRange n) (Vector.replicate n false))

theorem line_spec (f : Fin n → ℕ) :
    Judges (line f) ((∀ i, f i < n) ∧ Function.Injective f) (4*n) := by
  have t := (mark_spec f (List.finRange n) (Vector.replicate n false)).add n
  rw [List.length_finRange,show n+3*n = 4*n by omega] at t
  apply t.congr
  rw [Fresh,List.nodup_map_iff_inj_on (List.nodup_finRange n)]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun i => (b _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)).choose,
      fun i j => a i (List.mem_finRange _) j (List.mem_finRange _)⟩
  rintro ⟨a,b⟩
  refine ⟨fun _ _ _ _ => @b _ _,fun x hx => ?_⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact ⟨a i,Vector.getElem_replicate _⟩

end QIso.Supplement.Grids
