import Quasigroup.IncidenceAtlas
import Quasigroup.ChartSelector

/-! (F13) uses exactly the equality tested by a cycle. We count
the *range* of a pair map into marked directions, keeping the zero
code even when the prime characteristic is two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Projective.World
open Geometry Geometry.Rank Geometry.Term Finset Entropy
universe u
variable {X : Type u} [DecidableEq X] {B : Frame X} {W : World B} {F : Patch B}
    {A : Finset W.Letter} {a b : W.Letter}

def sumLabel (a b : W.Letter) := label (four a b 0 0)

theorem sum_placed (ha : B.In F.area a.val) (hb : B.In F.area b.val) :
    F.Placed (sumLabel a b) (read F a + read F b) := by
  let t := four a b 0 0
  have h : contains F t.args := by
    intro x hx
    simp only [t,args,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · trivial
    · trivial
  simpa only [sumLabel,t,Term.value,read_zero,add_zero] using label_placed h t.self

theorem sum_rank (a b c d : W.Letter) :
    sumLabel a b = sumLabel c d ↔ W.atlas.R.r {four a b (-c) (-d)} = 0 := by
  obtain ⟨F,h⟩ := common_patch _ (Atlas.six a b c d (-c) (-d))
  have x := sum_placed (a := a) (b := b) (h a (by simp)) (h b (by simp))
  have y := sum_placed (a := c) (b := d) (h c (by simp)) (h d (by simp))
  change _ ↔ W.rank.r {four a b (-c) (-d)} = 0
  rw [(chart h).null (four a b (-c) (-d)) (by simp [Uses])]
  change _ ↔ (read F a + read F b) + (read F (-c) + read F (-d)) = 0
  rw [Letter.read_neg (h c (by simp)),Letter.read_neg (h d (by simp)),
    add_comm (-(read F c)),← neg_add_rev,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · intro e; rw [e] at x; exact x.unique y
  intro e
  rw [e] at x
  exact x.same_label y

variable [Fintype X]

def p2 (W : World B) := univ.filter fun d => ∃ S ⊆ W.O, S.card ≤ 2 ∧ B.N.Has S d

theorem p2_covered (W : World B) (d : X) (h : d ∈ W.p2) :
    ∃ F : Patch B, d ∈ F.area := by
  obtain ⟨S,sub,small,e⟩ := (mem_filter.mp h).2
  obtain ⟨F,a⟩ := W.patches _ sub (small.trans (by decide))
  exact ⟨F,F.closed a e⟩

theorem sum_in (a b : W.Letter) : B.In W.p2 (sumLabel a b) := by
  let S := B.support a.val ∪ B.support b.val
  have small : S.card ≤ 2 := (card_union_le _ _).trans (Nat.add_le_add (B.small _) (B.small _))
  have sub : S ⊆ W.O := union_subset
    ((B.supported _ _).mpr a.inside) ((B.supported _ _).mpr b.inside)
  obtain ⟨F,h⟩ := W.patches S sub (small.trans (by decide))
  have sa : B.In S a.val := (B.supported _ _).mp subset_union_left
  have sb : B.In S b.val := (B.supported _ _).mp subset_union_right
  have eq := (sum_placed (a := a) (b := b) (sa.up h) (sb.up h)).dependent h
    (Submodule.add_mem _ ((F.eval_placed (sa.up h)).in_span sa)
      ((F.eval_placed (sb.up h)).in_span sb))
  cases e : sumLabel a b with
  | none => trivial
  | some d =>
    rw [e,Frame.support,singleton_union] at eq
    exact mem_filter.mpr ⟨mem_univ _,S,sub,small,eq⟩

def code (x : W.Letter × W.Letter) : B.Packet W.p2 :=
  ⟨sumLabel x.1 x.2,sum_in x.1 x.2⟩

theorem code_eq (x y : W.Letter × W.Letter) :
    code x = code y ↔ W.atlas.R.r {four x.1 x.2 (-y.1) (-y.2)} = 0 :=
  Subtype.ext_iff.trans (sum_rank _ _ _ _)

theorem pair_card (W : World B) :
    Nat.card (Set.range (@code X _ B W _)) ≤ 1 + (B.q-1)*W.p2.card := by
  rw [← B.packet_count W.p2_covered,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

theorem gap (W : World B) {s : ℕ} (room : W.atlas.Room s) (hs : 2 ≤ s) :
    (Atlas.rules room hs).gap ≤
      Real.logb 2 (↑(1 + (B.q-1)*W.p2.card : ℕ)) - Real.logb 2 (↑(1+(B.q-1)*W.O.card : ℕ)) := by
  obtain ⟨p,hp,e⟩ := W.prime_exists
  rw [Atlas.gap_label room hs (W.axes hp e) code code_eq,logValues,W.letters]
  refine sub_le_sub (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) le_rfl
  · exact_mod_cast (Nat.card_pos (α := Set.range (@code X _ B W _)))
  · exact_mod_cast W.pair_card

end QIso.Projective.World
