import Quasigroup.WindowRunWords
import Quasigroup.WindowRunSize

/-! Recover the doubling count by labeling the ordered pairs. Zero and the singletons are already represented among these pairs. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window
open Words
variable {A : Type u} {s : ℕ} {R : Rules A s}
variable [DecidableEq A]
variable [Fintype A] {names : List A} {test : Form A p → Form A p → Bool}

def double (names : List A) (test : Form A p → Form A p → Bool) (x : A × A) :=
  label (dictionary p 2 names) test (single p x.1 + single p x.2)

def pairCount (names : List A) (test : Form A p → Form A p → Bool) :=
  ((names.product names).map (double names test)).toFinset.card

def bound (names : List A) (test : Form A p → Form A p → Bool) :=
  radius p (pairCount names test) names.length

omit [DecidableEq A] [Fintype A] in
theorem range_size {B C : Type*} {f : A → B} {g : A → C}
    (h : ∀ i j, f i = f j ↔ g i = g j) : (Set.range f).ncard = (Set.range g).ncard := by
  apply Set.ncard_congr (fun _ ha => g (Classical.choose ha))
  · exact fun _ _ => Set.mem_range_self _
  · intro a b ha hb e
    exact (Classical.choose_spec ha).symm.trans (((h _ _).mpr e).trans (Classical.choose_spec hb))
  · rintro _ ⟨i,rfl⟩
    have hi : f i ∈ Set.range f := Set.mem_range_self _
    exact ⟨f i,hi,(h _ _).mp (Classical.choose_spec hi)⟩

variable [Fact p.Prime] (F : Words.Alphabet R p)
    (all : ∀ a, a ∈ names) (hs : 2 ≤ s) (valid : AgreesOn F.window s test)
include all hs valid

theorem double_eq (a b : A × A) :
    double names test a = double names test b ↔ R.pair a = R.pair b := by
  have V : AgreesOn F.window 2 test :=
    fun x y hx hy => valid _ _ (hx.trans hs) (hy.trans hs)
  have h (x : A × A) : F.window.size (unit p x.1 + unit p x.2) ≤ 2 :=
    (F.plus _ _).trans (by rw [F.weight_unit,F.weight_unit])
  rw [double,double,single_eq,← (covers F all hs).equal V (h a) (h b)]
  exact F.pair_eq hs a b

variable [Nonempty A]

theorem pair_count : pairCount names test = (R.values 2).ncard := by
  have e : (↑((names.product names).map (double names test)).toFinset : Set (Form A p)) =
      Set.range (double names test) := by
    ext y
    simp only [Finset.mem_coe,List.mem_toFinset,List.mem_map,Set.mem_range]
    exact ⟨fun ⟨x,_,hx⟩ => ⟨x,hx⟩,fun ⟨x,hx⟩ =>
      ⟨x,List.mem_product.mpr ⟨all _,all _⟩,hx⟩⟩
  rw [pairCount,← Set.ncard_coe_finset,e,← F.pairs hs]
  exact range_size (double_eq F all hs valid)

theorem bound_eq (len : names.length = Fintype.card A) :
    bound names test = limit p R.gap := by
  have hm : 0 < (R.values 2).ncard := by
    rw [← F.pairs hs,Set.ncard_pos (Set.finite_range _)]
    exact Set.range_nonempty _
  rw [bound,pair_count F all hs valid,len]
  exact radius_eq (Fact.out (p := p.Prime)).pos hm Fintype.card_pos

end QIso.WindowRun

