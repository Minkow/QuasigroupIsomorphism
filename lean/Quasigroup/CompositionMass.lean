import Quasigroup.NormalChain

/-!
# Log-order mass, with multiplicities, for a finite group

We use arbitrary kernel–quotient trees with abelian or simple leaves.
A budget for a subnormal chain bounds the cost of every such tree.
Conversely each tree supplies a chain at its own cost. This proves
uniqueness, monotonicity on sections and the extension formula
without needing to choose or compare lists of representatives.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Factors
open Subgroup Diagonal
universe u v
variable {G : Type u} [Group G] {H : Type v} [Group H] {x y c : ℝ}

theorem bits_nonneg (G : Type*) [Group G] [Finite G] : 0 ≤ bits G :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast (Nat.card_pos (α := G)))

theorem width_top_bot (G : Type*) [Group G] :
    width (⊤ : Subgroup G) ⊥ = bits G := by simp [width,bits]

theorem Budget.total (G : Type*) [Group G] [Finite G] : Budget G (bits G) := by
  refine .link bot_le ?_ (bits_nonneg G) (.inr (width_top_bot G).le)
  intro a _ b hb
  rw [mem_bot] at hb
  simp [hb]

theorem Budget.abelian (comm : ∀ a b : G, a * b = b * a) : Budget G 0 := by
  refine .link bot_le ?_ le_rfl (.inl ?_)
  · intro a _ b hb
    rw [mem_bot] at hb
    simp [hb]
  · exact commutator_le.mpr fun a _ b _ =>
      mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr (comm a b))

theorem Paid.simple_drop [IsSimpleGroup G] (nonab : Nonabelian G)
    {A B : Subgroup G} (h : Paid A B c) (ht : A = ⊤) :
    B = ⊤ ∨ B = ⊥ ∧ bits G ≤ c := by
  induction h with
  | @link A B r le norm _ bill =>
    subst A
    have hn : B.Normal := ⟨fun b hb a => norm a (mem_top _) b hb⟩
    rcases hn.eq_bot_or_eq_top with hb | hb
    · right
      refine ⟨hb,?_⟩
      rcases bill with free | paid
      · rw [perfect nonab,hb] at free
        exact (bot_ne_top (le_antisymm bot_le free)).elim
      · rwa [hb,width_top_bot] at paid
    · exact .inl hb
  | @join A B D r s p q h k =>
    rcases h ht with hb | ⟨hb,hr⟩
    · rcases k hb with hd | ⟨hd,hs⟩
      · exact .inl hd
      · exact .inr ⟨hd,hs.trans (le_add_of_nonneg_left p.nonneg)⟩
    · exact .inr ⟨bot_unique (q.le.trans hb.le),hr.trans (le_add_of_nonneg_right q.nonneg)⟩

section
variable [Finite G] [Finite H]

theorem Budget.restrict (h : Budget G x) (f : H →* G) (hf : Function.Injective f) :
    Budget H x := by
  have k := Paid.comap h f
  rwa [comap_top,MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff f).mpr hf] at k

theorem Budget.image (h : Budget G x) (f : G →* H) (hf : Function.Surjective f) :
    Budget H x := by
  have k := Paid.map h f
  rwa [map_top_of_surjective f hf,Subgroup.map_bot] at k

theorem Budget.extend (f : G →* H) (ker : Budget f.ker x) (out : Budget H y) :
    Budget G (x+y) := by
  have p := Paid.comap out f
  rw [comap_top,MonoidHom.comap_bot] at p
  have q := Paid.map ker f.ker.subtype
  rw [← MonoidHom.range_eq_map,range_subtype,Subgroup.map_bot] at q
  rw [add_comm]
  exact p.join q

theorem Budget.split (h : Budget G c) (f : G →* H) (hf : Function.Surjective f) :
    ∃ x y, x+y ≤ c ∧ Budget f.ker x ∧ Budget H y := by
  obtain ⟨a,b,le,p,q⟩ := Paid.split h f
  rw [map_top_of_surjective f hf,Subgroup.map_bot] at p
  rw [comap_top,MonoidHom.comap_bot,ker_subtype] at q
  exact ⟨b,a,add_comm b a ▸ le,q,p⟩
end

/-- Leaves count each occurrence separately. A finite abelian leaf may
be left unsplit, since all of its simple factors cost zero. -/
inductive Mass : (G : Type u) → [Group G] → ℝ → Prop
  | comm {G : Type u} [Group G] : (∀ a b : G, a*b = b*a) → Mass G 0
  | simple {G : Type u} [Group G] [IsSimpleGroup G] : Nonabelian G → Mass G (bits G)
  | ext {G H : Type u} [Group G] [Group H] {x y : ℝ}
      (f : G →* H) (hf : Function.Surjective f) :
      Mass f.ker x → Mass H y → Mass G (x+y)

theorem Mass.paid [fG : Finite G] (m : Mass G c) : Budget G c := by
  revert fG
  induction m with
  | comm h => intro; exact Budget.abelian h
  | simple _ => intro; exact Budget.total _
  | @ext G H _ _ a b f hf _ _ hp hq =>
    intro fG
    haveI : Finite H := Finite.of_surjective _ hf
    exact Budget.extend f hp hq

theorem Mass.le [fG : Finite G] (m : Mass G c) {r : ℝ} (h : Budget G r) : c ≤ r := by
  revert fG
  induction m generalizing r with
  | comm _ => intro; exact Paid.nonneg h
  | simple nonab =>
    intro fG
    rcases Paid.simple_drop nonab h rfl with ht | ⟨_,le⟩
    · exact (bot_ne_top ht).elim
    · exact le
  | @ext G H _ _ a b f hf _ _ hp hq =>
    intro fG
    haveI : Finite H := Finite.of_surjective _ hf
    obtain ⟨x,y,le,p,q⟩ := h.split f hf
    exact (add_le_add (hp p) (hq q)).trans le

theorem Mass.unique [Finite G] (m : Mass G c) (n : Mass G x) : c = x :=
  le_antisymm (m.le n.paid) (n.le m.paid)

theorem has_mass (G : Type u) [Group G] [Finite G] : ∃ c, Mass G c := by
  induction h : Nat.card G using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases comm : ∀ a b : G, a*b = b*a
    · exact ⟨_,.comm comm⟩
    push_neg at comm
    haveI : Nontrivial G := by
      obtain ⟨a,b,ne⟩ := comm
      exact ⟨a*b,b*a,ne⟩
    by_cases simple : IsSimpleGroup G
    · exact ⟨_,.simple comm⟩
    have hn : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      by_contra! hnone
      exact simple ⟨fun N nN => or_iff_not_imp_left.mpr (hnone N nN)⟩
    obtain ⟨N,hN,hb,ht⟩ := hn
    let f := QuotientGroup.mk' N
    have hk : Nat.card f.ker < n := by
      rw [← h,show f.ker = N from QuotientGroup.ker_mk' N]
      exact lt_of_le_of_ne N.card_le_card_group (fun e => ht (N.eq_top_of_card_eq e))
    have hq : Nat.card (G ⧸ N) < n := by
      rw [← h,← N.index_mul_card]
      change N.index < N.index * Nat.card N
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero index_ne_zero_of_finite)
        ((one_lt_card_iff_ne_bot N).mpr hb)
    obtain ⟨x,p⟩ := ih _ hk f.ker rfl
    obtain ⟨y,q⟩ := ih _ hq (G ⧸ N) rfl
    exact ⟨_,.ext f (QuotientGroup.mk'_surjective N) p q⟩

end QIso.Factors
