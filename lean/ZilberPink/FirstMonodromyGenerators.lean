import ZilberPink.FirstMonodromyPath
import ZilberPink.ZTPunctured

/-! A finite family of loops detects all fixed initial values independently
of the differential equation. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open PathCover Filter Set unitInterval
open scoped Topology
noncomputable section

variable {D : Set ℂ} {α : Type} {R : (ℂ → α) → ℂ → Prop}

def Table.loops (C : Table D R) (x : D) : FundamentalGroup D x →* Equiv.Perm α where
  toFun g := g.toPath.lift (fun γ => C.transport.move γ) (fun _ _ h => C.transport.homotopic h)
  map_one' := by
    apply Equiv.ext
    intro a
    change C.transport.move (Path.refl x) a = a
    have he : Along R (Path.refl x) (fun _ => a) := fun _ =>
      ⟨_,C.solves x a _ (C.mem x),Eventually.of_forall fun _ => (C.initial x a).symm⟩
    exact C.endpoint he
  map_mul' g h := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    obtain ⟨η,hη⟩ := Path.Homotopic.Quotient.mk_surjective h.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    change FundamentalGroup.fromPath (.mk η) = h at hη
    subst g
    subst h
    exact C.transport.compose η γ

theorem Table.loops_apply (C : Table D R) {x : D} (γ : Path x x) :
    C.loops x (.fromPath (.mk γ)) = C.transport.move γ := rfl

def Generates {D : Set ℂ} {x : D} (S : Set (Path x x)) : Prop :=
  Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) = ⊤

theorem exists_generating_loops (P : Finset ℂ) (x : punctured P) :
    ∃ S : Set (Path x x), S.Finite ∧ Generates S := by
  obtain ⟨T,hT,hg⟩ := Coordinates.AffineLine.finite_alphabet P x
  have he (g : FundamentalGroup (punctured P) x) :
      ∃ γ : Path x x, FundamentalGroup.fromPath (.mk γ) = g := Path.Homotopic.Quotient.mk_surjective g.toPath
  choose f hf using he
  refine ⟨f '' T,hT.image _,?_⟩
  rw [Generates,← image_comp,show (fun γ => FundamentalGroup.fromPath (.mk γ)) ∘ f = id from funext hf,image_id]
  exact hg

theorem Generates.fixed {x : D} {S : Set (Path x x)} (hS : Generates S) (C : Table D R) (E : α) :
    (∀ γ : Path x x, C.transport.move γ E = E) ↔ (∀ γ ∈ S, C.transport.move γ E = E) := by
  refine ⟨fun h γ _ => h γ,fun h γ => ?_⟩
  have hu (g : FundamentalGroup D x) : C.loops x g E = E := by
    have ht : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hS];trivial
    induction ht using Submonoid.closure_induction with
    | mem g h₁ =>
      obtain ⟨η,hη,rfl⟩ := h₁
      exact h η hη
    | one => rw [map_one];rfl
    | mul g k _ _ h₁ h₂ =>
      rw [map_mul]
      change C.loops x g (C.loops x k E) = E
      rw [h₂,h₁]
  exact hu (.fromPath (.mk γ))

theorem exists_loop_tests (P : Finset ℂ) (x : punctured P) :
    ∃ S : Set (Path x x), S.Finite ∧ ∀ (α : Type) (R : (ℂ → α) → ℂ → Prop)
      (C : Table (punctured P) R) (E : α),
      (∀ γ : Path x x, C.transport.move γ E = E) ↔ (∀ γ ∈ S, C.transport.move γ E = E) := by
  obtain ⟨S,hS,h⟩ := exists_generating_loops P x
  exact ⟨S,hS,fun _ _ C E => h.fixed C E⟩

end
end ZilberPink.Fuchsian.Infinitesimal
