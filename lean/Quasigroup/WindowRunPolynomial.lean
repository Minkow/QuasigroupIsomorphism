import Quasigroup.WindowRunInvoice
import Quasigroup.WindowRunExit
import Quasigroup.ZCoordinates

/-! A common bound for each list length suffices. The degree is fixed before the characteristic, alphabet, window and input size are chosen. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window

variable {N n z : ℕ}

structure Within (B x e : ℕ) : Prop where
  base : 2 ≤ B
  le : x ≤ B^e

namespace Within
variable {B x y i j : ℕ}

theorem single (h : 2 ≤ B) (a : x ≤ B) : Within B x 1 := ⟨h, by simpa using a⟩

theorem times (a : Within B x i) (b : Within B y j) : Within B (x*y) (i+j) :=
  ⟨a.base,(Nat.mul_le_mul a.le b.le).trans_eq (pow_add _ _ _).symm⟩

theorem plus (a : Within B x i) (b : Within B y j) : Within B (x+y) (max i j + 1) := by
  have h := a.base
  have p : 0 < B := by omega
  refine ⟨h,?_⟩
  have e := a.le.trans (Nat.pow_le_pow_right p (le_max_left i j))
  have f := b.le.trans (Nat.pow_le_pow_right p (le_max_right i j))
  rw [pow_succ']
  exact (Nat.add_le_add e f).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ h))

end Within

structure Envelope (n N p r B : ℕ) : Prop where
  big : 16 ≤ B
  ambient : n ≤ B
  letters : N+1 ≤ B
  span : r ≤ B
  dict : (N+1)^r ≤ B
  long : (N+1)^(8*r) ≤ B
  pairs : (N+1)^2 ≤ B
  rounds : steps N r ≤ B
  queries : (N*N)^r ≤ B
  scales : p^r ≤ B

theorem polynomial {B : ℕ} (e : Envelope n N p r B) :
    slots n N p r ≤ B^15 := by
  have big := e.big
  have k : 2 ≤ B := by omega
  have unit := Within.single k (show 1 ≤ B by omega)
  have c := Within.single k k
  have f := Within.single k (show 4 ≤ B by omega)
  have m := Within.single k big
  have a := Within.single k e.ambient
  have x := Within.single k e.letters
  have l := Within.single k ((Nat.le_succ N).trans e.letters)
  have r' := Within.single k e.span
  have d := Within.single k e.dict
  have w := Within.single k e.long
  have t := Within.single k e.rounds
  have q := Within.single k e.queries
  have h := Within.single k e.scales
  have U := t.times (q.times (d.times h))
  have V := (((d.plus w).plus ((l.times l).times (Within.single k e.pairs))).plus U)
  have T := (t.times q).times (d.plus ((f.times l).times l))
  have H := (T.plus (U.times (d.plus unit))).times w
  have J := (((((c.times l).plus unit).times a).times d).times l).times ((d.times w).plus unit)
  have K := c.plus (((m.times r').plus f).times x)
  exact (((V.plus H).plus J).times K).le

end QIso.WindowRun

/-! Uniformly bound all list lengths in terms of the original input order, keeping the alphabet and characteristic as distinct variables. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window

variable {N n z : ℕ}

theorem envelope (hn : 2 ≤ n) (hN : N ≤ n^5) (hp : p ≤ n^4) (hr : r ≤ n) :
    Envelope n N p r (n^(50*(r+1))) := by
  have h : 0 < n := by omega
  have cover (k : ℕ) (e : k ≤ 50*(r+1)) : n^k ≤ n^(50*(r+1)) :=
    Nat.pow_le_pow_right h e
  have low : 1 ≤ n^5 := one_le_pow₀ h
  have mid : N+1 ≤ n^6 := by
    refine (show N+1 ≤ 2*n^5 by omega).trans ?_
    exact (Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' _ _).symm
  have rounds : steps N r ≤ n^7 := by
    have le : N.log2 ≤ N := by
      by_cases hN0 : N = 0
      · subst N; decide
      exact (Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (by omega))).le
    have q : n ≤ n^6 := Nat.le_self_pow (by decide) _
    rw [steps]
    exact (show N.log2+1+(5*r+31)/32 ≤ 2*n^6 by omega).trans
      ((Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' _ _).symm)
  have mul {a i : ℕ} (e : a ≤ n^i) (j : ℕ) (b : i*j ≤ 50*(r+1)) :
      a^j ≤ n^(50*(r+1)) := by
    exact (Nat.pow_le_pow_left e j).trans ((pow_mul _ _ _).symm.le.trans (cover _ b))
  have n' := (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans (cover _ (by omega))
  refine ⟨?_,n',mid.trans (cover _ (by omega)),hr.trans n',
    mul mid _ (by omega),mul mid _ (by omega),mul mid _ (by omega),
    rounds.trans (cover _ (by omega)),?_,mul hp _ (by omega)⟩
  · exact (Nat.pow_le_pow_left hn 4).trans (cover _ (by omega))
  · have hsq : N*N ≤ n^(5+5) := (Nat.mul_le_mul hN hN).trans_eq (pow_add _ _ _).symm
    exact mul hsq _ (by omega)

theorem slots_le (hn : 2 ≤ n) (hN : N ≤ n^5) (hp : p ≤ n^4) (hr : r ≤ n) :
    slots n N p r ≤ n^(750*(r+1)) := by
  refine (polynomial (envelope hn hN hp hr)).trans_eq ?_
  rw [← pow_mul,show 50*(r+1)*15 = 750*(r+1) by omega]

end QIso.WindowRun

/-! Both the radius contribution and the number of pair directions fit with room to spare at the growing scale z. These are inequalities at the same z, without a fixed-radius constant. -/
noncomputable section
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window

variable {N n z : ℕ}

open Geometry Geometry.ZScale

theorem short_margin (hz : large z) (cap : r ≤ 10^35*z^7) : 750*(r+1) ≤ z^12 := by
  have t : 750*(10^35+1) ≤ z^5 :=
    (by decide : 750*(10^35+1) ≤ (10^36:ℕ)^5).trans (Nat.pow_le_pow_left hz _)
  have one : 1 ≤ z^7 := one_le_pow₀ hz.pos
  rw [show 12 = 5+7 by decide,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ t)
  rw [mul_assoc,add_mul,one_mul]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pair_margin (hz : large z) :
    4 + 3*L z*(B z+L z) ≤ z^12 := by
  have t : 10^20 ≤ z^7 := (by decide : 10^20 ≤ 10^36).trans
    (hz.trans (Nat.le_self_pow (by decide) _))
  have d := degree hz.pos
  rw [show 12 = 7+5 by decide,pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ t)
  omega

theorem pair_total {m x : ℕ} (j : Ready n z) (sub : m ≤ n) (small : ZScale.bound z ≤ n)
    (pairs : x ≤ m*(ZScale.bound z)^(3*L z*(B z+L z))) : 5*x ≤ n^(z^12) := by
  have a := j.lowerN
  have p : 0 < n := by omega
  refine (Nat.mul_le_mul ((by decide : 5 ≤ 2^3).trans (Nat.pow_le_pow_left a 3))
    (pairs.trans (Nat.mul_le_mul sub (Nat.pow_le_pow_left small _)))).trans ?_
  rw [← pow_succ',← pow_add]
  have h := pair_margin j.largeZ
  exact Nat.pow_le_pow_right p (by omega)

end QIso.WindowRun
end

/-! Reserve a frame scan and the full list budget at every positive exit. The estimate applies to any accepted layout over the current set, including one with a different ordering of the letters. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Rank Geometry.Probe Geometry.FSize Geometry.ZScale
variable {α : Type u} [Fintype α] {X : Type v} [DecidableEq X] [Fintype X]
    {P : Table α} {A : Finset X} {z n M : ℕ}
    {vy : VeblenYoung.{v}} {G : OrbitData P X (ZScale.bound z) M}
    (U : G.Output A vy)

def alphabetSize := Fintype.card (U.seeds.world vy (by decide)).Letter

def wordLimit := Entropy.Window.limit U.prime (U.seeds.law vy (by decide) U.fit U.hs).gap

def ticket (n : ℕ) :=
  5*U.U.F.pairSet.card + slots n (alphabetSize U) U.prime (wordLimit U)

theorem sizes (j : Ready n z) (sub : A.card ≤ n) (small : ZScale.bound z ≤ n) :
    alphabetSize U ≤ n^5 ∧ U.prime ≤ n^4 := by
  have hc : 2*ZScale.bound z^3 ≤ n^4 :=
    (Nat.mul_le_mul j.lowerN (Nat.pow_le_pow_left small _)).trans_eq (pow_succ' _ _).symm
  have hm := card_pos.mpr (show A.Nonempty from ⟨_,U.U.start.property⟩)
  have e := Estimates.letters_above hm U.order U.U.direction_count.2
    (U.seeds.alphabet_size vy (by decide))
  exact ⟨e.trans ((Nat.mul_le_mul hc sub).trans_eq (pow_succ _ _).symm),U.prime_le.trans hc⟩

theorem length_ok (hz : large z) : 750*(wordLimit U+1) ≤ z^12 :=
  short_margin hz (ZScale.radius hz.pos U.hp.pos U.prime_le U.gap)

theorem ticket_le (j : Ready n z) (sub : A.card ≤ n) (small : ZScale.bound z ≤ n)
    (wide : z^12 ≤ n) : ticket U n ≤ n^(2*z^12) := by
  have a := j.lowerN
  have pos : 0 < n := by omega
  have r := length_ok U j.largeZ
  have d := sizes U j sub small
  have h := (slots_le j.lowerN d.1 d.2 (show wordLimit U ≤ n by omega)).trans
    (Nat.pow_le_pow_right pos r)
  have k := pair_total j sub small U.U.pairs
  have t : 1 ≤ z^12 := one_le_pow₀ j.largeZ.pos
  rw [ticket]
  refine (Nat.add_le_add k h).trans ?_
  rw [← two_mul]
  refine (Nat.mul_le_mul_right _ a).trans ?_
  rw [← pow_succ']
  exact Nat.pow_le_pow_right pos (by omega)

end QIso.WindowRun
end
