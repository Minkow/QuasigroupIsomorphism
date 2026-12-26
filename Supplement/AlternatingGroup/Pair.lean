import Supplement.AlternatingGroup.Generation

/-!
# Two generators of every alternating group on at least five letters

Run a cycle on the remaining letters. If its sign is negative, swap
the distinguished endpoints as well. Conjugation then transports our
three-cycles along the orbit, possibly reversing orientation.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.AltAction
open Equiv Perm Subgroup Finset
universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {a b : I}

theorem shift (ab : a ≠ b) :
    ∃ (σ : Perm I) (g : alternatingGroup I), σ.IsCycleOn ↑(rest a b) ∧
      (∀ i ∈ rest a b, g.val i = σ i) ∧
      ((g.val a = a ∧ g.val b = b) ∨ (g.val a = b ∧ g.val b = a)) := by
  obtain ⟨σ,u,v⟩ := Finset.exists_cycleOn (rest a b)
  have fa : σ a = a := notMem_support.mp (fun m => (mem_rest.mp (v m)).1 rfl)
  have fb : σ b = b := notMem_support.mp (fun m => (mem_rest.mp (v m)).2 rfl)
  rcases Int.units_eq_one_or (sign σ) with pos|neg
  · exact ⟨σ,⟨σ,mem_alternatingGroup.mpr pos⟩,u,fun _ _ => rfl,Or.inl ⟨fa,fb⟩⟩
  have e : σ * swap a b ∈ alternatingGroup I := by
    rw [mem_alternatingGroup,Perm.sign_mul,sign_swap ab,neg,neg_mul_neg,one_mul]
  refine ⟨σ,⟨_,e⟩,u,?_,Or.inr ?_⟩
  · intro i m
    change (σ * swap a b) i = _
    rw [mul_apply,swap_apply_of_ne_of_ne (mem_rest.mp m).1 (mem_rest.mp m).2]
  change (σ * swap a b) a = b ∧ (σ * swap a b) b = a
  simp [fa,fb]

theorem follow (ab : a ≠ b) {g : alternatingGroup I} {H : Subgroup (alternatingGroup I)}
    (m : g ∈ H) (ends : (g.val a = a ∧ g.val b = b) ∨ (g.val a = b ∧ g.val b = a))
    (i j : rest a b) (image : g.val i.val = j.val) (w : spoke ab i ∈ H) :
    spoke ab j ∈ H := by
  have eq : (g * spoke ab i * g⁻¹).val =
      swap (g.val b) (g.val a) * swap (g.val b) j.val := by
    change g.val * (swap b a * swap b i.val) * g.val⁻¹ = _
    rw [←mul_assoc, mul_swap_eq_swap_mul g.val b a,mul_assoc _ g.val (swap b i.val),
      mul_swap_eq_swap_mul g.val b i.val,image,←mul_assoc _ _ g.val, mul_inv_cancel_right]
  have z := H.mul_mem (H.mul_mem m w) (H.inv_mem m)
  rcases ends with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v] at eq
    exact (Subtype.ext eq : g * spoke ab i * g⁻¹ = spoke ab j) ▸ z
  rw [u,v,mul_swap_eq_swap_mul,swap_apply_left,swap_apply_of_ne_of_ne
    (mem_rest.mp j.property).1 (mem_rest.mp j.property).2,swap_comm a b] at eq
  have t : g * spoke ab i * g⁻¹ = (spoke ab j)⁻¹ := by
    apply Subtype.ext
    change _ = (swap b a * swap b j.val)⁻¹
    rw [eq,mul_inv_rev,swap_inv,swap_inv]
  rwa [t,inv_mem_iff] at z

theorem pair (h : 5 ≤ Fintype.card I) :
    ∃ x y : alternatingGroup I, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨a,b,ab⟩ := edge h
  obtain ⟨i⟩ := third ab h
  obtain ⟨σ,g,u,v,ends⟩ := shift ab
  let H := Subgroup.closure ({g,spoke ab i} : Set (alternatingGroup I))
  have m : g ∈ H := Subgroup.subset_closure (by simp)
  refine ⟨g,spoke ab i,generate ab ?_⟩
  have orbit (n : ℕ) : ∃ j : rest a b, j.val = (σ^n) i.val ∧ spoke ab j ∈ H := by
    induction n with
    | zero => exact ⟨i,by simp,Subgroup.subset_closure (by simp)⟩
    | succ n ih =>
      obtain ⟨j,e,w⟩ := ih
      let k : ↥(rest a b) := ⟨σ j.val,u.apply_mem_iff.mpr j.property⟩
      refine ⟨k,?_,follow ab m ends j k (v _ j.property) w⟩
      rw [pow_succ',mul_apply,←e]
  intro j
  obtain ⟨n,_,eq⟩ := u.exists_pow_eq i.property j.property
  obtain ⟨k,t,l⟩ := orbit n
  exact (Subtype.ext (t.trans eq) : k = j) ▸ l

end QIso.Supplement.AltAction
