import ZilberPink.FrameTaylorLocal
import ZilberPink.FrameTaylorPlaces
import ZilberPink.ArithmeticFrameFamily

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover FrameTaylor OrbitDescent.Jet
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}

/-- The field and denominator include the centers and every Taylor
coefficient in each of the finite fibers over them. -/
theorem uniform_taylor (h : M.IsArithmetic) {I : Type} [Finite I] (u : I → M.Ω → ℂ)
    (hu : ∀ i, Regular M (u i)) {T : Finset ℂ} (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ (∀ t ∈ T, Clears L N 1 t) ∧
      ∀ x : M.Ω, (M.π x).val ∈ T → ∀ i, IntegralAt L N (along M x (u i)) := by
  classical
  let S := {x : M.Ω | (M.π x).val ∈ T}
  have hS : S.Finite := by
    have ht : (Subtype.val ⁻¹' (T : Set ℂ) : Set (PathCover.punctured P)).Finite :=
      T.finite_toSet.preimage Subtype.val_injective.injOn
    exact ht.preimage' (fun t _ => (M.S.size t).1)
  haveI := hS.to_subtype
  let v : T ⊕ (S × I) → ℂ → ℂ := Sum.elim (fun t _ => t.val)
    (fun q => along M q.1.val (u q.2))
  have hv (b) : Eisenstein (v b) := by
    rcases b with t | ⟨x,i⟩
    · exact Eisenstein.const (hT t t.property)
    exact (hu i).eisenstein h x.val (hT _ x.property)
  obtain ⟨L,N,hL,hN,hv⟩ := simultaneous hv
  refine ⟨L,N,hL,hN,fun t ht => ?_,fun x hx i => hv (.inr (⟨x,hx⟩,i))⟩
  simpa [v,coeff,Clears] using hv (.inl ⟨t,ht⟩) 0

variable {G : Type} [Group G] [Finite G] {D : Deck M G} {h : M.IsArithmetic}

theorem Frame.taylor (A : Frame D h) {T : Finset ℂ} (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ (∀ t ∈ T, Clears L N 1 t) ∧
      ∀ x : M.Ω, (M.π x).val ∈ T → ∀ i, IntegralAt L N (along M x (A.coefficient i)) :=
  uniform_taylor h A.coefficient A.coefficient_regular hT

end
end ZilberPink.ArithmeticFrame
