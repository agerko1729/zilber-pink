import ZilberPink.ACHLift
import ZilberPink.ACDGrowth

/-!
# Logarithmic period frames for a holomorphic punctured disk

After a finite power substitution, the actual transported flag
is a nilpotent flow applied to a holomorphic frame invertible
at zero. The marked Weil diagonal has polynomial growth in
the logarithmic parameter.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix NormedSpace HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X}

/-- The sign is for column coordinates obtained by transport back to x. -/
structure LogDisk (p : ℂ) (r : ℝ) (f : ℂ → X) (x : X) (T : RationalChange d) where
  m : ℕ
  pos : 0 < m
  N : Mat d
  nilp : IsNilpotent N
  rational : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N
  peripheral : exp (-N) = T.l ^ m
  A : ℂ → Mat d
  analytic : AnalyticAt ℂ A 0
  det : (A 0).det ≠ 0
  C : ℝ
  b : ℕ
  nonneg : 0 ≤ C
  marked : ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := f (powerDisk p r m t)
    (A t).det ≠ 0 ∧ ∃ γ : Path (M.point y) (M.point x),
      V.transportChange γ ∈ integralFlagTransports V.label (V.Q y) (V.Q x) (V.H y y) (phase N (logCoord t) * A t) ∧
        ∀ i, (weilForm V.weight V.label (V.Q x) ((V.transportChange γ).l * V.H y y) i i).re ≤ C * ‖logCoord t‖^b

theorem holomorphicDisk_logFrame (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    Nonempty (V.LogDisk p r f x (V.transportChange
      ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ))) := by
  obtain ⟨m,N,k,A,hm,hN,hrat,hA,h⟩ := V.exists_halfplane_twist hf hr hr' γ
  let H := V.flatFrame (f ∘ param p r k) A
  obtain ⟨F,hF,h₀,hf'⟩ := h.extension
  obtain ⟨C,b,hC,hb⟩ := h.diagonal
  refine ⟨⟨m,hm,-N,h.nilp.neg,fun σ => by rw [map_neg,hrat],by simpa only [neg_neg] using hN,
    F,hF,h₀,C,b,hC,?_⟩⟩
  filter_upwards [hf',hb,eventually_disk] with t ht hb ht'
  let z := logParameter k m (Complex.log t)
  let y := f (powerDisk p r m t)
  have hz : z ∈ upper := logParameter_mem h.pos m (by rw [Complex.exp_log ht'.1]; exact ht'.2.le)
  have he : (f ∘ param p r k) z = y := by
    simp only [Function.comp_apply,z,param_logParameter p r h.pos.ne',Complex.exp_log ht'.1,y]
  have hs := (hA z hz).1
  rw [he] at hs
  obtain ⟨δ,hδ⟩ := hs
  have he' : (V.transportChange δ).l * V.H y y = diskFrame H k m t := by
    change _ = (A z).l * V.H ((f ∘ param p r k) z) ((f ∘ param p r k) z)
    rw [hδ,he]
  have ht'' : phase (-N) (logCoord t) = phase N (-logCoord t) := by simp [phase]
  refine ⟨ht.1,δ,⟨V.transportChange_integral δ,V.transportChange_isometry δ,fun l => ?_⟩,?_⟩
  · rw [ht'',ht.2 l,← he']
    exact (columnSpace_mul ..).symm
  rw [he']
  exact hb

end
end ZilberPink.Coordinates.Variation
