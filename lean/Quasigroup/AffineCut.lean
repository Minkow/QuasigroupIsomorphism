import Quasigroup.SplitRows

/-! One-slot intersections for translates of the row subgroups. The
success case records an exact parametrization and a length bound.
Rejection stops at a missing unary or row intersection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Active
open Subgroup
universe u v w a b
variable {I : Type u} {K : I → Type v} {M : I → Type w}
    [∀ i, Group (K i)] [∀ i, Group (M i)]
    {L : Subgroup (∀ i, K i)} {o : I}

namespace System
variable {J : Type a} {strip : J → Finset I} (A : System K strip)

variable {A} {b : Offsets K strip} {x : ∀ i, K i} {z : Offsets (fun i => ↥(A.unary i)) strip}

theorem reduction (ok : A.admissible b x) (pick : A.pull A.emb b x z) (y : ∀ i, K i) :
    A.accepts b y ↔ ∃ t, A.cut.accepts z t ∧ x * product A.emb t = y := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := (unary_shift ok).mp (necessary h)
    exact ⟨t,(pull_iff pick t).mpr h,rfl⟩
  rintro ⟨t,h,rfl⟩
  exact (pull_iff pick t).mp h

theorem need_pick (ok : A.admissible b x) {y} (sol : A.accepts b y) :
    ∃ z, A.pull A.emb b x z := by
  obtain ⟨t,rfl⟩ := (unary_shift ok).mp (necessary sol)
  exact ⟨fun j => read _ (strip j) t,fun j => sol j⟩

structure Reduced (A : System K strip) (b : Offsets K strip) where
  iso : A.Normalized
  base : ∀ i, K i
  shifts : Offsets iso.N strip
  solve : ∀ y, A.accepts b y ↔
    ∃ t, (A.region iso.f).accepts shifts t ∧ base * product iso.f t = y
  steps : ℕ
  price : 2^steps * Nat.card (∀ i, iso.N i) ≤ Nat.card (∀ i, K i)

namespace Reduced

def finish [∀ i, Finite (K i)] (h : A.Full) (b : Offsets K strip) : Reduced A b where
  iso := ⟨K,fun _ => MonoidHom.id _,fun _ _ _ e => e,h,fun x _ => ⟨x,rfl⟩⟩
  base := 1
  shifts := b
  solve y := by
    simp only [one_mul]
    exact ⟨fun hy => ⟨y,hy,rfl⟩,fun ⟨t,h,e⟩ => (show t = y from e) ▸ (show A.accepts b t from h)⟩
  steps := 0
  price := by rw [pow_zero,one_mul]

def push [Finite I] [∀ i, Finite (K i)] (h : ¬A.Full)
    (ok : A.admissible b x) (pick : A.pull A.emb b x z) (r : A.cut.Reduced z) :
    A.Reduced b where
  iso := r.iso.push
  base := x * product A.emb r.base
  shifts := r.shifts
  solve y := by
    rw [reduction ok pick]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨w,hw,rfl⟩ := (r.solve t).mp ht
      exact ⟨w,hw,by rw [map_mul,mul_assoc]; rfl⟩
    rintro ⟨w,hw,rfl⟩
    exact ⟨_,(r.solve _).mpr ⟨w,hw,rfl⟩,by rw [map_mul,mul_assoc]; rfl⟩
  steps := r.steps+1
  price := by
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul_left 2 r.price).trans (A.half h)

theorem unique (r : A.Reduced b) : Function.Injective
    (fun t => r.base * product r.iso.f t) := by
  intro s t e
  exact funext fun i => r.iso.inj i (congrFun (mul_left_cancel e) i)

end Reduced

inductive Failed : {K : I → Type v} → [∀ i, Group (K i)] →
    System K strip → Offsets K strip → ℕ → Prop where
  | slot {K : I → Type v} [∀ i, Group (K i)] {A : System K strip}
      {b : Offsets K strip} (h : ¬A.Full) (empty : ¬∃ x, A.admissible b x) : Failed A b 0
  | row {K : I → Type v} [∀ i, Group (K i)] {A : System K strip}
      {b : Offsets K strip} {x : ∀ i, K i} (h : ¬A.Full) (ok : A.admissible b x) (empty : ¬∃ z, A.pull A.emb b x z) :
      Failed A b 0
  | next {K : I → Type v} [∀ i, Group (K i)] {A : System K strip}
      {b : Offsets K strip} {x : ∀ i, K i} {z : Offsets (fun i => ↥(A.unary i)) strip}
      {n : ℕ} (h : ¬A.Full) (ok : A.admissible b x) (pick : A.pull A.emb b x z)
      (later : Failed A.cut z n) : Failed A b (n+1)

theorem Failed.sound {n} (f : Failed A b n) : ¬∃ y, A.accepts b y := by
  induction f with
  | slot _ empty => exact fun ⟨_,h⟩ => empty ⟨_,necessary h⟩
  | row _ ok empty => exact fun ⟨_,h⟩ => empty (need_pick ok h)
  | next _ ok pick _ ih =>
    rintro ⟨y,h⟩
    obtain ⟨t,ht,_⟩ := (reduction ok pick y).mp h
    exact ih ⟨t,ht⟩

theorem reduce {W : I → Type v} [∀ i, Group (W i)] [Finite I] [∀ i, Finite (W i)]
    (B : System W strip) (b : Offsets W strip) :
    Nonempty (B.Reduced b) ∨ ∃ n, Failed B b n ∧ 2^n ≤ Nat.card (∀ i, W i) := by
  by_cases h : B.Full
  · exact .inl ⟨Reduced.finish h b⟩
  by_cases has : ∃ x, B.admissible b x
  · obtain ⟨x,ok⟩ := has
    by_cases can : ∃ z, B.pull B.emb b x z
    · obtain ⟨z,pick⟩ := can
      rcases reduce B.cut z with r|⟨n,f,hn⟩
      · obtain ⟨r⟩ := r
        exact .inl ⟨Reduced.push h ok pick r⟩
      exact .inr ⟨n+1,.next h ok pick f,by
        rw [pow_succ']; exact (Nat.mul_le_mul_left 2 hn).trans (B.half h)⟩
    exact .inr ⟨0,.row h ok can,by rw [pow_zero]; exact Nat.card_pos⟩
  exact .inr ⟨0,.slot h has,by rw [pow_zero]; exact Nat.card_pos⟩
termination_by Nat.card (∀ i, W i)
decreasing_by exact B.decrease h

end System
end QIso.Glue.Active
