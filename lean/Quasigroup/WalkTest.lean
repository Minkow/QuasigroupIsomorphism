import Quasigroup.WalkChoice

/-! The multiset test is defined by successful lifts. All admissible
lifts in the length window give the very same truth value. -/
set_option autoImplicit false
namespace QIso.Geometry
open Finset Walk
universe u
variable {A : Type u} [DecidableEq A] [Zero A] [InvolutiveNeg A] {P : Atlas A} {s : ℕ}

namespace Walk
section
omit [DecidableEq A] [Zero A] [InvolutiveNeg A]
def word (l : List (A × A)) : Multiset A := letters l

@[simp] theorem word_nil : word ([] : List (A × A)) = 0 := rfl
@[simp] theorem word_cons (a v : A) (l : List (A × A)) :
    word ((a,v)::l) = {v} + word l := rfl
@[simp] theorem word_append (l k : List (A × A)) : word (l ++ k) = word l + word k := by
  rw [word,letters_append,← Multiset.coe_add]
  rfl
@[simp] theorem word_card (l : List (A × A)) : (word l).card = l.length := by
  simp [word]
end

theorem lift_list (room : P.Room s) (x : List A) (fit : x.length ≤ 100*s) :
    ∃ l, Good P l ∧ letters l = x := by
  obtain ⟨D,dim⟩ := room
  have hc := x.toFinset_card_le
  obtain ⟨V,hV,new,_⟩ := P.points.choose_list D x.toFinset x.length (by omega)
  obtain ⟨l,hv,hl⟩ := pair_up V x hV
  exact ⟨l,by rwa [Good,hv,hl],hl⟩

theorem lift_pair (room : P.Room s) (x y : Multiset A) (fit : x.card + y.card ≤ 100*s) :
    ∃ l k, Good P (l ++ k) ∧ word l = x ∧ word k = y := by
  obtain ⟨l,g,h⟩ := lift_list room (x.toList ++ y.toList) (by simpa using fit)
  refine ⟨l.take x.toList.length,l.drop x.toList.length,by rwa [List.take_append_drop],?_,?_⟩
  · have e : letters (l.take x.toList.length) = x.toList :=
      List.map_take.trans (by rw [show l.map Prod.snd = _ from h,List.take_left])
    rw [word,e,Multiset.coe_toList]
  · have e : letters (l.drop x.toList.length) = y.toList :=
      List.map_drop.trans (by rw [show l.map Prod.snd = _ from h,List.drop_left])
    rw [word,e,Multiset.coe_toList]

end Walk

namespace Atlas

def Z (P : Atlas A) (x : Multiset A) : Prop :=
  ∃ l, Good P l ∧ word l = x ∧ Dep P l

theorem test_at {l : List (A × A)} (room : P.Room s) (fit : l.length ≤ 100*s)
    (good : Good P l) : P.Z (word l) ↔ Dep P l := by
  refine ⟨?_,fun e => ⟨l,good,rfl,e⟩⟩
  rintro ⟨k,hk,eq,pass⟩
  exact (well_defined room fit (Multiset.coe_eq_coe.mp eq.symm) good hk).mpr pass

theorem empty (P : Atlas A) : P.Z 0 :=
  ⟨[],Rank.adds_nil _ _,rfl,Or.inl rfl⟩

theorem test_one (room : P.Room s) (hs : 0 < s) (v : A) : P.Z {v} ↔ v = 0 := by
  obtain ⟨l,g,h⟩ := lift_list room [v] (by simp; omega)
  rcases l with _|⟨⟨a,w⟩,_|⟨x,l⟩⟩
  · cases h
  · simp only [letters_cons,List.cons.injEq] at h
    obtain ⟨rfl,_⟩ := h
    rw [← show word [(a,w)] = {w} by simp,test_at room (by simp; omega) g,single]
  · cases h

theorem test_two (room : P.Room s) (hs : 0 < s) (v w : A) :
    P.Z ({v} + {-w}) ↔ v = w := by
  obtain ⟨l,g,h⟩ := lift_list room [v,-w] (by simp; omega)
  rcases l with _|⟨⟨a,x⟩,_|⟨⟨b,y⟩,_|⟨z,l⟩⟩⟩
  · cases h
  · cases h
  · simp only [letters_cons,List.cons.injEq] at h
    obtain ⟨rfl,rfl,_⟩ := h
    rw [← show word [(a,x),(b,-w)] = {x} + {-w} by simp,
      test_at room (by simp; omega) g,two g]
  · cases h

end Atlas
end QIso.Geometry
