import Quasigroup.WindowLists

/-!
# Materializing a trial from one list of pairs

Try all p^r linear combinations of r differences and translate the
current table by each. The long representatives have length at most 3r.
Reading off a short representative for each distinct value is sufficient
to reconstruct the addition table.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset
namespace QIso.Entropy.Window
open Law
universe u
variable {Ω : Type*} {G V : Type u} [AddCommGroup G] [AddCommGroup V]
  {W : Window G} {X : Ω → G} {r p : ℕ} {C D : Set G}

theorem length.plus_mem (hc : W.length r C) (hr : r ≤ W.radius)
    {x y : G} (hx : W.size x ≤ W.radius) (hy : W.size y ≤ W.radius)
    (h : W.view x ∈ C) (k : W.view y ∈ C) : W.view (x+y) ∈ C := by
  obtain ⟨_,_,_,S,rfl⟩ := hc
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨i+j,(S.plus i j).trans
    (W.merge ((S.short _).trans hr) hx ((S.short _).trans hr) hy hi hj)⟩

theorem length.scale_mem (hc : W.length r C) (hr : 2*r ≤ W.radius)
    {x : G} (hx : W.size x ≤ W.radius) (h : W.view x ∈ C) (n : ℕ) :
    W.view (n • x) ∈ C := by
  obtain ⟨_,_,_,S,rfl⟩ := hc
  obtain ⟨i,hi⟩ := h
  exact ⟨n • i,(S.scales hr n i).symm.trans
    (W.linear _ _ _ ((S.short _).trans (by omega)) hx hi)⟩

theorem length.sum_mem {I : Type*} (hc : W.length r C) (hr : r ≤ W.radius)
    (s : Finset I) (x : I → G) (hx : ∀ i, W.size (x i) ≤ 2)
    (h : ∀ i, W.view (x i) ∈ C) (room : s.card*2 ≤ W.radius) :
    W.view (∑ i ∈ s, x i) ∈ C := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using hc.zero
  | insert i s hi ih =>
    rw [sum_insert hi]
    rw [card_insert_of_notMem hi] at room
    exact hc.plus_mem hr ((hx i).trans (by omega))
      ((W.uniform_sum s x (fun i _ => hx i)).trans (by omega)) (h i) (ih (by omega))

def shortValues (W : Window G) (r : ℕ) := W.view '' {x | W.size x ≤ r}

theorem length.short (hc : W.length r C) : C ⊆ W.shortValues r := by
  obtain ⟨_,_,_,S,rfl⟩ := hc
  rintro _ ⟨i,rfl⟩
  exact ⟨_,S.short i,rfl⟩

theorem length.recover {t : ℕ} (hc : W.length t C) (ht : t ≤ W.radius)
    (hr : r ≤ W.radius) (short : C ⊆ W.shortValues r) : W.length r C := by
  obtain ⟨V,g,f,S,rfl⟩ := hc
  have get (i : V) : ∃ x, W.size x ≤ r ∧ W.view x = W.view (S.rep i) :=
    short (Set.mem_range_self i)
  choose x hx e using get
  exact ⟨V,g,f,S.recode x hx e ht hr,S.same_code e⟩

def directions (X : Ω → G) (v : Fin r → Ω × Ω) (i : Fin r) :=
  X (v i).1 - X (v i).2

theorem directions_short (hx : W.Fits X 1) (v : Fin r → Ω × Ω) (i : Fin r) :
    W.size (directions X v i) ≤ 2 := (W.sub _ _).trans (Nat.add_le_add (hx _) (hx _))

variable [NeZero p] (hP : ∀ x : G, p • x = 0)

theorem combination_short (hP : ∀ x : G, p • x = 0) (hx : W.Fits X 1)
    (v : Fin r → Ω × Ω) (c : Fin r → ZMod p) :
    W.size (combine hP (directions X v) c) ≤ r*2 := by
  have h := W.uniform_sum univ (fun i => (c i).val • directions X v i) (r := 2)
    (fun i _ => (W.scale _ _).trans (directions_short hx v i))
  simpa only [card_univ,Fintype.card_fin] using h

namespace Space
variable (S : W.Space V r)

def raw (S : W.Space V r) (hP : ∀ x : G, p • x = 0)
    (X : Ω → G) (v : Fin r → Ω × Ω) (c : V × (Fin r → ZMod p)) :=
  S.rep c.1 + combine hP (directions X v) c.2

def expand (S : W.Space V r) (hP : ∀ x : G, p • x = 0)
    (X : Ω → G) (v : Fin r → Ω × Ω) := Set.range (W.view ∘ S.raw hP X v)

def presentation (S : W.Space V r) (hP : ∀ x : G, p • x = 0)
    (hx : W.Fits X 1) (room : 4*r ≤ W.radius)
    (v : Fin r → Ω × Ω) : W.Presentation (V × (Fin r → ZMod p)) (3*r) where
  rep := S.raw hP X v
  short c := (W.add _ _).trans ((Nat.add_le_add (S.short _) (combination_short hP hx _ _)).trans
    (by omega))
  zero := by simpa [raw] using S.zero
  plus x y := by
    unfold raw
    simp only [Prod.fst_add,Prod.snd_add,map_add]
    rw [add_add_add_comm (S.rep x.1)]
    have short := W.add (combine hP (directions X v) x.2) (combine hP (directions X v) y.2)
    have hx' := combination_short hP hx v x.2
    have hy' := combination_short hP hx v y.2
    exact W.merge ((S.short _).trans (by omega))
      ((W.add _ _).trans ((Nat.add_le_add (S.short _) (S.short _)).trans (by omega)))
      (by omega) (by omega) (S.plus _ _) rfl
  cap := by omega

theorem length_expand [Finite V] (hP : ∀ x : G, p • x = 0)
    (hx : W.Fits X 1) (room : 4*r ≤ W.radius) (v : Fin r → Ω × Ω) :
    W.length (3*r) (S.expand hP X v) := by
  let P := S.presentation hP hx room v
  refine ⟨_,_,inferInstance,P.actual,?_⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨P.lift i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨P.project i,P.lift_law i⟩

theorem base_expand (hP : ∀ x : G, p • x = 0) (X : Ω → G) (v : Fin r → Ω × Ω) :
    S.code ⊆ S.expand hP X v := by
  rintro _ ⟨i,rfl⟩
  exact ⟨(i,0),by simp [raw]⟩

theorem points_expand (hP : ∀ x : G, p • x = 0)
    (hx : W.Fits X 1) (room : 4*r ≤ W.radius) (v : Fin r → Ω × Ω) :
    W.points X v ⊆ S.expand hP X v := by
  rintro _ ⟨i,rfl⟩
  have h : directions X v i ∈ (combine hP (directions X v)).range := by
    rw [combine_range]
    exact AddSubgroup.subset_closure (Set.mem_range_self i)
  obtain ⟨c,hc⟩ := h
  refine ⟨(0,c),?_⟩
  change W.view (S.rep 0 + combine _ _ _) = W.view (directions X v i)
  rw [hc]
  have hb := directions_short hx v i
  have hi := i.isLt
  have ht := W.merge ((S.short 0).trans (by omega)) (W.zero.le.trans (Nat.zero_le _))
    (hb.trans (by omega)) (hb.trans (by omega)) S.zero rfl
  rwa [zero_add] at ht

theorem expand_le (hP : ∀ x : G, p • x = 0)
    (hx : W.Fits X 1) (room : 4*r ≤ W.radius) (v : Fin r → Ω × Ω)
    (hd : W.length r D) (base : S.code ⊆ D) (sub : W.points X v ⊆ D) :
    S.expand hP X v ⊆ D := by
  rintro _ ⟨⟨j,c⟩,rfl⟩
  refine hd.plus_mem (by omega) ((S.short j).trans (by omega))
    ((combination_short hP hx v c).trans (by omega)) (base (Set.mem_range_self j)) ?_
  apply hd.sum_mem (by omega) univ (fun i => (c i).val • directions X v i)
  · exact fun i => (W.scale _ _).trans (directions_short hx v i)
  · intro i
    have hi := i.isLt
    exact hd.scale_mem (by omega) ((directions_short hx v i).trans (by omega))
      (sub (Set.mem_range_self i)) _
  · rw [card_univ,Fintype.card_fin]
    omega

end Space
end QIso.Entropy.Window
