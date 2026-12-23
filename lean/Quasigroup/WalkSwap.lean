import Quasigroup.WalkPeel

/-! Adjacent exchanges of letters and single changes of auxiliaries
are justified by one splice. This includes the loop of length two. -/
set_option autoImplicit false
namespace QIso.Geometry.Walk
open Finset Term
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {l k p : List (A × A)} {a b c v w : A}

theorem change_next (h : Good P ((a,v)::(b,w)::l)) (h' : Good P ((a,v)::(c,w)::l)) :
    Dep P ((a,v)::(b,w)::l) ↔ Dep P ((a,v)::(c,w)::l) := by
  rw [Dep,Dep,splice h,splice h']
  simp

theorem exchange_next (h : Good P ((a,v)::(b,w)::l)) :
    Good P ((a,w)::(b,v)::l) ∧
    (Dep P ((a,v)::(b,w)::l) ↔ Dep P ((a,w)::(b,v)::l)) := by
  have h' : Good P ((a,w)::(b,v)::l) := by
    simp only [Good,letters_cons,verts_cons,List.toFinset_cons] at *
    rwa [insert_comm]
  refine ⟨h',?_⟩
  rw [Dep,Dep,splice h,splice h',P.permute_pair _ _ v w]
  simp

theorem change_first (h : Good P ((b,w)::l)) (h' : Good P ((c,w)::l)) :
    Dep P ((b,w)::l) ↔ Dep P ((c,w)::l) := by
  induction l using List.reverseRecOn with
  | nil => rw [single,single]
  | append_singleton l x _ =>
    obtain ⟨a,v⟩ := x
    rw [← List.cons_append,good_rot] at h h'
    rw [← List.cons_append,← List.cons_append,dep_rot P _ [(a,v)],dep_rot P _ [(a,v)]]
    exact change_next h h'

theorem change (h : Good P (p ++ (b,w)::l)) (h' : Good P (p ++ (c,w)::l)) :
    Dep P (p ++ (b,w)::l) ↔ Dep P (p ++ (c,w)::l) := by
  rw [good_rot] at h h'
  rw [dep_rot P p,dep_rot P p]
  exact change_first h h'

theorem exchange (h : Good P (p ++ (a,v)::(b,w)::l)) :
    Good P (p ++ (a,w)::(b,v)::l) ∧
    (Dep P (p ++ (a,v)::(b,w)::l) ↔ Dep P (p ++ (a,w)::(b,v)::l)) := by
  rw [good_rot,List.cons_append,List.cons_append] at h
  rw [good_rot,dep_rot P p,dep_rot P p]
  exact exchange_next h

theorem add_zero (ne : l ≠ []) (h : Good P (l ++ [(a,0)])) :
    Dep P (l ++ [(a,0)]) ↔ Dep P l := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton l x _ =>
    obtain ⟨b,v⟩ := x
    rw [List.append_assoc,good_rot P l] at h
    rw [List.append_assoc,dep_rot P l,dep_rot P l]
    exact merge_zero h

/-- Lift any permutation of a suffix of the letters to the path. -/
theorem arrange_at {x y : List A} (e : x.Perm y) (p l : List (A × A))
    (h : Good P (p ++ l)) (q : letters l = x) :
    ∃ k, letters k = y ∧ Good P (p ++ k) ∧ (Dep P (p ++ l) ↔ Dep P (p ++ k)) := by
  induction e generalizing p l with
  | nil => exact ⟨l,q,h,Iff.rfl⟩
  | cons v e ih =>
    cases l with
    | nil => cases q
    | cons z l =>
      obtain ⟨a,w⟩ := z
      rw [letters_cons,List.cons.injEq] at q
      obtain ⟨rfl,ql⟩ := q
      obtain ⟨k,g,r,s⟩ := ih (p ++ [(a,w)]) l (by simpa using h) ql
      exact ⟨(a,w)::k,by simp [g],by simpa using r,by simpa using s⟩
  | swap x y t =>
    rcases l with _|⟨⟨a,v⟩,_|⟨⟨b,w⟩,l⟩⟩
    · cases q
    · cases q
    simp only [letters_cons,List.cons.injEq] at q
    obtain ⟨rfl,rfl,rfl⟩ := q
    exact ⟨(a,w)::(b,v)::l,rfl,exchange h⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨k,g,r,s⟩ := ih₁ p l h q
    obtain ⟨u,a,b,c⟩ := ih₂ p k r g
    exact ⟨u,a,b,s.trans c⟩

theorem arrange {y : List A} (h : Good P l) (e : (letters l).Perm y) :
    ∃ k, letters k = y ∧ Good P k ∧ (Dep P l ↔ Dep P k) :=
  arrange_at e [] l h rfl

end QIso.Geometry.Walk
