import Quasigroup.Unary

/-! Repeat the one-slot test as often as necessary. The final
independent coordinate inclusions cover the entire solution kernel. -/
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

structure Normalized (A : System K strip) where
  N : I → Type v
  [group : ∀ i, Group (N i)]
  [finite : ∀ i, Finite (N i)]
  f : ∀ i, N i →* K i
  inj : ∀ i, Function.Injective (f i)
  full : (A.region f).Full
  cover : ∀ x, A.solution x → ∃ y, product f y = x

attribute [instance] Normalized.group Normalized.finite

namespace Normalized
variable {A} (t : Normalized A)

theorem equal : (A.region t.f).kernel.map (product t.f) = A.kernel := by
  ext x
  rw [Subgroup.mem_map,A.member]
  constructor
  · rintro ⟨y,e,rfl⟩
    exact ((A.region t.f).member y).mp e
  intro h
  obtain ⟨y,rfl⟩ := t.cover x h
  exact ⟨y,((A.region t.f).member _).mpr h,rfl⟩

theorem keeps {j : J} {i : ↥(strip j)} (r : Only (A.rows j) i) :
    Only ((A.region t.f).rows j) i := A.region_only r t.f t.inj

def push (s : A.cut.Normalized) : Normalized A where
  N := s.N
  f i := (A.emb i).comp (s.f i)
  inj i := Subtype.val_injective.comp (s.inj i)
  full := s.full
  cover x h := by
    obtain ⟨a,rfl⟩ := A.covers h
    obtain ⟨b,rfl⟩ := s.cover a h
    exact ⟨b,rfl⟩

end Normalized

theorem normalize {W : I → Type v} [∀ i, Group (W i)] [Finite I] [∀ i, Finite (W i)]
    (B : System W strip) : Nonempty B.Normalized := by
  by_cases h : B.Full
  · exact ⟨⟨W,fun _ => MonoidHom.id _,fun _ _ _ e => e,h,fun x _ => ⟨x,rfl⟩⟩⟩
  obtain ⟨s⟩ := normalize B.cut
  exact ⟨Normalized.push s⟩
termination_by Nat.card (∀ i, W i)
decreasing_by exact B.decrease h

end System
end QIso.Glue.Active
