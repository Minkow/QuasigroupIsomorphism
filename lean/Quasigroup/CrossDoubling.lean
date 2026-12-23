import Quasigroup.CrossDifferences

/-! A vanishing product of length n on M gives one of length
2n-1 on the additive endomorphisms. Move each letter left or right. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

variable {I : Type w} {s : I → G} {ρ : Rep G M} {n : ℕ}

theorem sandwich {E : Type*} [Ring E] (A B x y X : E) (inv : x*y = 1)
    (comm : Commute y B) (l : A*(x-1)*X*B = 0) (r : A*X*((x-1)*B) = 0) :
    A*(x*X*y-X)*B = 0 := by
  have e : x*X*y-X = ((x-1)*X-X*(x-1))*y := by
    rw [sub_mul,sub_mul,one_mul,mul_sub,mul_one,sub_mul,sub_mul,
      mul_assoc X x y,inv,mul_one]
    abel
  rw [e,←mul_assoc,mul_assoc _ y B,comm.eq,←mul_assoc,
    mul_sub,←mul_assoc,←mul_assoc,sub_mul,l,mul_assoc (A*X) (x-1) B,r,
    sub_zero,zero_mul]

theorem split_word (h : Kills ρ s n) (c : ∀ i j, Commute (s i) (s j))
    (X : End M) (L T R : List I) (nd : (L++T++R).Nodup)
    (len : 2*n ≤ (L++T++R).length+1) :
    word ρ s L * (word (adj ρ) s T X) * word ρ s R = 0 := by
  induction T generalizing L R with
  | nil =>
    rw [List.append_nil] at nd len
    rw [List.length_append] at len
    rcases (show n ≤ L.length ∨ n ≤ R.length by omega) with a|a
    · rw [h _ (List.nodup_append.mp nd).1 a,zero_mul,zero_mul]
    rw [h _ (List.nodup_append.mp nd).2.1 a,mul_zero]
  | cons i T ih =>
    rw [List.append_assoc,List.cons_append] at nd len
    change word ρ s L * (act (adj ρ) (s i) (word (adj ρ) s T X) -
      word (adj ρ) s T X) * word ρ s R = 0
    rw [conjugate]
    apply sandwich
    · rw [←map_mul,mul_inv_cancel,map_one]
    · exact word_comm R (fun j _ => (c i j).inv_left)
    · have a := ih (L++[i]) R
      rw [List.append_assoc,List.append_assoc,List.singleton_append] at a
      have f := a nd len
      rw [word_append,word_cons,word_nil,mul_one] at f
      exact f
    have p : (L++(T++i::R)).Perm (L++i::(T++R)) :=
      List.perm_middle.append_left _
    have a := ih L (i::R)
    rw [List.append_assoc] at a
    rw [word_cons] at a
    exact a (p.nodup_iff.mpr nd) (by rw [p.length_eq]; exact len)

theorem Kills.doubled (h : Kills ρ s n) (c : ∀ i j, Commute (s i) (s j)) :
    Kills (adj ρ) s (2*n-1) := by
  intro L d t
  apply AddMonoidHom.ext
  intro X
  have a := split_word h c X [] L []
  simp only [List.nil_append,List.append_nil,word_nil,one_mul,mul_one] at a
  exact a d (by omega)

end QIso.Cross
