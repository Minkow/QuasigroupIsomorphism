import Quasigroup.OmegaBounds

/-!
# Five-letter blocks (§8)

We construct the product embedding, including leftover letters, and
obtain the least-index lower bound for Alt(5) by its coset action.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Overlap Diagonal Subgroup Equiv

theorem simple_perm_bound (T : Type*) [Group T] [Finite T] [IsSimpleGroup T] :
    Nat.card T ≤ (leastIndex T).factorial := by
  obtain ⟨H,ne,eq⟩ := attained T
  let ρ := MulAction.toPermHom T (T ⧸ H)
  have h : ρ.ker ≤ H := by
    simpa only [Subgroup.normalCore_eq_ker] using H.normalCore_le
  have hk : ρ.ker = ⊥ :=
    (inferInstance : ρ.ker.Normal).eq_bot_or_eq_top.resolve_right
      (fun e => ne (top_unique (e.ge.trans h)))
  have he := Nat.card_le_card_of_injective ρ ((MonoidHom.ker_eq_bot_iff ρ).mp hk)
  rwa [Nat.card_perm,← H.index_eq_card,eq] at he

theorem five_nonabelian : Nonabelian (Alt 5) := by
  by_contra! ab
  unfold Nonabelian at ab
  push_neg at ab
  have h : Subgroup.center (Alt 5) = ⊤ := by
    apply top_unique
    intro x _
    exact Subgroup.mem_center_iff.mpr (fun _ => ab _ _)
  rw [alternatingGroup.center_eq_bot (by simp)] at h
  exact bot_ne_top h

theorem five_index : leastIndex (Alt 5) = 5 := by
  refine le_antisymm (alt_index (l := 5) ⟨le_rfl,⟨MulEquiv.refl _⟩⟩) ?_
  by_contra! h
  have bound := (simple_perm_bound (Alt 5)).trans
    (Nat.factorial_le (show leastIndex (Alt 5) ≤ 4 by omega))
  have he := alt_order (l := 5) (by decide)
  norm_num [Nat.factorial] at bound he
  omega

theorem join_alt {l k m : ℕ} (eq : l+k = m) :
    ∃ f : Alt l × Alt k →* Alt m, Function.Injective f := by
  let e : Fin l ⊕ Fin k ≃ Fin m := Fintype.equivOfCardEq (by simp [eq])
  let f : Alt l × Alt k →* Perm (Fin l) × Perm (Fin k) :=
    (alternatingGroup _).subtype.prodMap (alternatingGroup _).subtype
  let g := e.permCongrHom.toMonoidHom.comp ((Perm.sumCongrHom _ _).comp f)
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hj : Function.Injective g := e.permCongrHom.injective.comp
    (Perm.sumCongrHom_injective.comp hi)
  have ht (x : Alt l × Alt k) : g x ∈ alternatingGroup (Fin m) := by
    rw [Perm.mem_alternatingGroup]
    change Perm.sign (e.permCongr (Perm.sumCongr x.1.val x.2.val)) = 1
    rw [Perm.sign_permCongr,Perm.sign_sumCongr,Perm.mem_alternatingGroup.mp x.1.property,
      Perm.mem_alternatingGroup.mp x.2.property,one_mul]
  exact ⟨g.codRestrict _ ht,fun _ _ he => hj (congrArg Subtype.val he)⟩

theorem five_blocks {k l : ℕ} (room : 5*k ≤ l) :
    ∃ f : (Fin k → Alt 5) →* Alt l, Function.Injective f := by
  induction k generalizing l with
  | zero => exact ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ k ih =>
    obtain ⟨f,hf⟩ := ih (l := l-5) (by omega)
    obtain ⟨g,hg⟩ := join_alt (l := 5) (k := l-5) (m := l) (by omega)
    let a : (Fin (k+1) → Alt 5) →* Alt 5 × Alt (l-5) := {
      toFun x := (x 0,f (fun i => x i.succ))
      map_one' := Prod.ext rfl (map_one f)
      map_mul' x y := Prod.ext rfl (map_mul f (fun i => x i.succ) (fun i => y i.succ))
    }
    have inj : Function.Injective a := by
      intro x y e
      funext i
      cases i using Fin.cases with
      | zero => exact congrArg Prod.fst e
      | succ j =>
        have eq : (fun i : Fin k => x i.succ) = (fun i => y i.succ) := hf (congrArg Prod.snd e)
        exact congrFun eq j
    exact ⟨g.comp a,hg.comp inj⟩

theorem alternating_replacement {T : Type*} [Group T] [IsSimpleGroup T]
    (nonab : Nonabelian T) {l : ℕ} (h : Alternating T l) :
    (∃ f : (Fin (l/5) → Alt 5) →* T, Function.Injective f) ∧
      factorWeight T ≤ 4 * ∑ _ : Fin (l/5), Real.logb 2 (leastIndex (Alt 5)) := by
  obtain ⟨f,hf⟩ := five_blocks (l := l) (k := l/5) (by omega)
  obtain ⟨e⟩ := h.2
  refine ⟨⟨e.symm.toMonoidHom.comp f,e.symm.injective.comp hf⟩,?_⟩
  rw [factor_alt nonab h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  exact alternating_charge h.1 five_index.ge

end QIso.Factors
