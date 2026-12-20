import ZilberPink.ConjugateReturnModel
import ZilberPink.FirstMonodromyComparison
import ZilberPink.FirstMonodromyBetti

/-!
# Descent from the ordinary monodromy of one independent scalar conjugate
-/

namespace ZilberPink.Fuchsian.ConjugateReturn

open Matrix Filter Coordinates FilteredLine AffineLine PathCover Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r} {x : punctured P}
    {S : Set (Path x x)} (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (C : Realization V A)
    (ha : LogarithmicEnds P A) (hs : Generates S)

def Matches (V : Variation (model P) r) (S : Set (Path x x)) (B : ℂ → Mat r) : Prop :=
  ∃ L : Mat r, L.det ≠ 0 ∧ ∀ γ ∈ S, returnMatrix B γ L = V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))

include hp C ha hs in
theorem matches_iff (σ : ArithmeticAut) :
    Matches V S (conjugate σ A) ↔ Iso P (fun _ => 0) (data A) (act (data A) σ) := by
  rw [data_act,iso_iff ha (C.conjugate_logarithmicEnds ha hp σ)]
  let M := C.C (of x.val x.property) x.val
  have hd : M.det ≠ 0 := C.det (of x.val x.property)
  have he (N : Mat r) (hn : N.det ≠ 0) := hs.return_eq_iff_comparison
    (show AnalyticOnNhd ℂ A (punctured P) from fun _ ht => C.analytic_connection ht)
    (conjugate_analytic hp C ha σ) hd hn
  constructor
  · rintro ⟨N,hn,hN⟩
    obtain ⟨F,hF,_,hk⟩ := (he N hn).mp (fun γ hγ => (C.returnMatrix_eq_betti γ).trans (hN γ hγ).symm)
    exact ⟨F,hF,hk⟩
  rintro ⟨F,hF,hk⟩
  let N := F x.val * M
  have hn : N.det ≠ 0 := by rw [show N = _ from rfl,det_mul]; exact mul_ne_zero (hk _ x.property) hd
  have hv : F x.val = N * M⁻¹ := by rw [show N = _ from rfl,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one]
  have hh := (he N hn).mpr ⟨F,hF,hv,hk⟩
  exact ⟨N,hn,fun γ hγ => (hh γ hγ).symm.trans (C.returnMatrix_eq_betti γ)⟩

include hp C ha hs in
theorem iff_one {σ : ArithmeticAut} (hi : IndependentAt P (data A) σ) :
    ArithmeticConnection V ↔ Matches V S (conjugate σ A) := by
  rw [model_iff C ha,arithmetic_iff_one hp (data_regular (C.regular_of_logarithmicEnds ha)) hi,matches_iff hp C ha hs]

include hp C ha hs in
theorem iff_all : ArithmeticConnection V ↔ ∀ σ, Matches V S (conjugate σ A) := by
  rw [model_iff C ha,arithmeticModel_iff_invariant hp (data_regular (C.regular_of_logarithmicEnds ha))]
  exact forall_congr' fun σ => (matches_iff hp C ha hs σ).symm

end
end ZilberPink.Fuchsian.ConjugateReturn
