import ZilberPink.ConjugateClosureAction
import ZilberPink.FirstMonodromyComparison
import ZilberPink.PlaneConjugateEnds

/-!
# Logarithmic ends and continuation of polynomial representations
-/

namespace ZilberPink.Fuchsian.TensorAction

open Matrix Filter Coordinates Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} (D : TensorAction r s) {T : Mat r} {p : ℂ} {U A : ℂ → Mat r} {P : Finset ℂ}

theorem linear (h : LinearAt A U p) : LinearAt (D.dF ∘ A) (D.F ∘ U) p :=
  ((D.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt p h).congr_deriv (D.left _ _)

theorem horizontal {X Y : Mat r} (h : HasDerivAt U (X * U p - U p * Y) p) :
    HasDerivAt (D.F ∘ U) (D.dF X * D.F (U p) - D.F (U p) * D.dF Y) p := by
  apply ((D.analytic _).differentiableAt.hasFDerivAt.comp_hasDerivAt p h).congr_deriv
  rw [map_sub]
  exact congrArg₂ (· - ·) (D.left (U p) X) (D.right (U p) Y)

theorem mero (h : MeromorphicAt U p) : MeromorphicAt (D.F ∘ U) p :=
  PlaneVariation.meromorphic_entries fun i j => (D.entry i j).mero h

theorem log_frame (h : LogFrameAt A p) : LogFrameAt (D.dF ∘ A) p := by
  obtain ⟨C,T,K,hc,hd,he⟩ := h
  obtain ⟨L,hL,hL'⟩ := D.dF.bound
  refine ⟨D.F ∘ C,D.dF ∘ T,L*K,D.mero hc,?_,?_⟩
  · exact (D.mero hd).congr (he.mono fun _ ht => D.inv ht.1)
  filter_upwards [he] with t ht
  refine ⟨D.det_ne ht.1,D.horizontal ht.2.1,?_⟩
  exact (mul_le_mul_of_nonneg_left (hL' _) (norm_nonneg _)).trans
    ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left ht.2.2 hL.le))

theorem ends (h : LogarithmicEnds P A) : LogarithmicEnds P (D.dF ∘ A) := by
  have he : atInfinity (D.dF ∘ A) = D.dF ∘ atInfinity A := funext fun z => (D.dF.map_smul _ _).symm
  exact ⟨fun p hp => D.log_frame (h.finite p hp),he.symm ▸ D.log_frame h.infinite⟩

theorem acted (σ : ArithmeticAut) (A : ℂ → Mat r) :
    conjugate σ (D.dF ∘ A) = D.dF ∘ conjugate σ A := funext fun _ => D.dmap σ _

variable {Ω : Set ℂ}

theorem coeff (ha : AnalyticOnNhd ℂ A Ω) : AnalyticOnNhd ℂ (D.dF ∘ A) Ω :=
  fun z hz => (D.dF.analyticAt _).comp (ha z hz)

theorem returns (ha : AnalyticOnNhd ℂ A Ω) {x : Ω} (γ : Path x x) (hT : T.det ≠ 0) :
    returnMatrix (D.dF ∘ A) γ (D.F T) = D.F (returnMatrix A γ T) := by
  obtain ⟨u,hu,h₀,_⟩ := (linearTable ha).transport.continuation γ T
  have hi : Along (LinearAt (D.dF ∘ A)) γ (D.F ∘ u) := by
    intro t
    obtain ⟨V,hV,he⟩ := hu t
    exact ⟨D.F ∘ V,hV.mono fun _ h => D.linear h,he.mono fun _ h => congrArg D.F h⟩
  rw [returnMatrix_eq (fun t => D.coeff ha _ (γ t).property) hi (congrArg D.F h₀),
    returnMatrix_eq (fun t => ha _ (γ t).property) hu h₀,D.mul,D.inv hT]
  rfl

end
end ZilberPink.Fuchsian.TensorAction
