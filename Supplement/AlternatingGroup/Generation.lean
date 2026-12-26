import Supplement.AlternatingGroup.Stars

/-!
# Generation by cycles sharing an edge
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

omit [Fintype I] in
theorem two_swaps {L : Subgroup (Perm I)}
    (h : ∀ i, i ≠ b → swap b a * swap b i ∈ L)
    {s t : Perm I} (x : s.IsSwap) (y : t.IsSwap) : s*t ∈ L := by
  have around (i j : I) (u : i ≠ b) (v : j ≠ b) : swap b i * swap b j ∈ L := by
    have z := L.mul_mem (L.inv_mem (h i u)) (h j v)
    rwa [mul_inv_rev,swap_inv,swap_inv,mul_assoc,←mul_assoc (swap b a),swap_mul_self,one_mul] at z
  have end_swap (s : Perm I) (hs : s.IsSwap) : s * swap b a ∈ L := by
    obtain ⟨i,j,ij,rfl⟩ := hs
    by_cases u : i = b
    · subst i
      simpa only [mul_inv_rev,swap_inv] using L.inv_mem (h j ij.symm)
    by_cases v : j = b
    · subst j
      rw [swap_comm i]
      simpa only [mul_inv_rev,swap_inv] using L.inv_mem (h i u)
    have z := L.mul_mem (around i j u v) (L.inv_mem (h i u))
    rwa [mul_inv_rev,swap_inv,swap_inv,←mul_assoc,swap_center ij.symm v] at z
  have z := L.mul_mem (end_swap _ x) (L.inv_mem (end_swap _ y))
  obtain ⟨i,j,_,rfl⟩ := y
  rwa [mul_inv_rev,swap_inv,swap_inv,←mul_assoc,mul_assoc s,swap_mul_self,mul_one] at z

theorem even_words {L : Subgroup (Perm I)}
    (h : ∀ {s t : Perm I}, s.IsSwap → t.IsSwap → s*t ∈ L) :
    alternatingGroup I ≤ L := by
  have aux (n : ℕ) (l : List (Perm I)) (u : ∀ g ∈ l, IsSwap g)
      (v : l.length = 2*n) : l.prod ∈ L := by
    induction n generalizing l with
    | zero => simp [List.length_eq_zero_iff.mp v]
    | succ n ih =>
      rw [Nat.mul_succ] at v
      obtain ⟨x,l,rfl⟩ := l.exists_of_length_succ v
      rw [List.length_cons,Nat.succ_inj] at v
      obtain ⟨y,l,rfl⟩ := l.exists_of_length_succ v
      rw [List.length_cons,Nat.succ_inj] at v
      rw [List.prod_cons,List.prod_cons,←mul_assoc]
      exact L.mul_mem (h (u x (by simp)) (u y (by simp)))
        (ih l (fun g m => u g (by simp [m])) v)
  intro σ m
  obtain ⟨l,rfl,u⟩ := truncSwapFactors σ
  obtain ⟨n,v⟩ := (prod_list_swap_mem_alternatingGroup_iff_even_length u).mp m
  rw [←two_mul] at v
  exact aux n l u v

theorem generate (ab : a ≠ b) {H : Subgroup (alternatingGroup I)}
    (m : ∀ i, spoke ab i ∈ H) : H = ⊤ := by
  let L := H.map (alternatingGroup I).subtype
  have h : ∀ i : I, i ≠ b → swap b a * swap b i ∈ L := by
    intro i u
    by_cases v : i = a
    · rw [v,swap_mul_self]
      exact L.one_mem
    let j : ↥(rest a b) := ⟨i,mem_rest.mpr ⟨v,u⟩⟩
    exact ⟨spoke ab j,m j,rfl⟩
  have e : alternatingGroup I ≤ L := even_words (two_swaps h)
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨x,hx,eq⟩ := e g.property
  exact (Subtype.ext eq : x = g) ▸ hx

theorem dense (ab : a ≠ b) : Subgroup.closure (Set.range (spoke ab)) = ⊤ :=
  generate ab fun i => Subgroup.subset_closure ⟨i,rfl⟩

end QIso.Supplement.AltAction
