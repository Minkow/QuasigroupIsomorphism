import Quasigroup.WalkSwap

/-! Comparing two complete auxiliary lists. First move to a disjoint
list, one position at a time. Then use a third list to bridge any pair. -/
set_option autoImplicit false
namespace QIso.Geometry.Walk
open Finset Term
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A]
    {P : Atlas A} {l k p : List (A × A)} {s : ℕ}

theorem move (eq : letters l = letters k)
    (fresh : P.points.Adds (letters (p ++ l)).toFinset (verts p ++ verts l ++ verts k)) :
    Dep P (p ++ l) ↔ Dep P (p ++ k) := by
  induction l generalizing p k with
  | nil =>
    have z := congrArg List.length eq
    simp at z
    cases k with
    | nil => rfl
    | cons => simp at z
  | cons x l ih =>
    obtain ⟨a,v⟩ := x
    cases k with
    | nil => cases eq
    | cons y k =>
      obtain ⟨b,w⟩ := y
      rw [letters_cons,letters_cons,List.cons.injEq] at eq
      obtain ⟨rfl,eq⟩ := eq
      have left : Good P (p ++ (a,v)::l) := by
        rw [Good,verts_append]
        exact fresh.prefix
      simp only [verts_cons,List.append_assoc,List.cons_append] at fresh
      have rem := (fresh.perm List.perm_middle).drop
      have next := rem.perm (List.Perm.append_left _ List.perm_middle)
      have right : Good P (p ++ (b,v)::l) := by
        rw [Good,verts_append,verts_cons,letters_append,letters_cons]
        rw [← List.cons_append,← List.append_assoc] at next
        simpa using next.prefix
      apply (change left right).trans
      have e := ih (p := p ++ [(b,v)]) eq (by simpa using next)
      simpa using e

theorem together (eq : letters l = letters k) (h : Good P l)
    (fresh : P.points.Adds ((verts l).toFinset ∪ (letters l).toFinset) (verts k)) :
    Dep P l ↔ Dep P k :=
  move (p := []) eq ((Rank.Adds.merge h fresh).swap)

theorem independent (room : P.Room s) (fit : l.length ≤ 100*s)
    (eq : letters l = letters k) (h : Good P l) (g : Good P k) :
    Dep P l ↔ Dep P k := by
  obtain ⟨D,dim⟩ := room
  let S := (verts l).toFinset ∪ (verts k).toFinset ∪ (letters l).toFinset
  have cost : l.length + S.card ≤ P.points.r D := by
    have a := (verts l).toFinset_card_le
    have b := (verts k).toFinset_card_le
    have c := (letters l).toFinset_card_le
    have len := congrArg List.length eq
    simp only [len_verts,len_letters] at a b c len
    have e := card_union_le (verts l).toFinset (verts k).toFinset
    have f := card_union_le ((verts l).toFinset ∪ (verts k).toFinset) (letters l).toFinset
    unfold S
    omega
  obtain ⟨V,hV,new,_⟩ := P.points.choose_list D S _ cost
  obtain ⟨w,hv,hw⟩ := pair_up V (letters l) (by simpa using hV)
  rw [← hv] at new
  have e := together hw.symm h (new.weaken (union_subset_union
    (show (verts l).toFinset ⊆ (verts l).toFinset ∪ (verts k).toFinset from subset_union_left)
    (Subset.refl _)))
  apply e.trans
  symm
  apply together (eq.symm.trans hw.symm) g
  rw [← eq]
  exact new.weaken (union_subset_union subset_union_right (Subset.refl _))

theorem well_defined (room : P.Room s) (fit : l.length ≤ 100*s)
    (perm : (letters l).Perm (letters k)) (h : Good P l) (g : Good P k) :
    Dep P l ↔ Dep P k := by
  obtain ⟨w,hw,gw,ew⟩ := arrange g perm.symm
  exact (independent room fit hw.symm h gw).trans ew.symm

end QIso.Geometry.Walk
