import ZilberPink.AARRows

/-!
# Horizontal flag samples without arithmetic base separation

Only the graph derivatives will be used on the source. The
separated base for comparison will be the displaced sequence.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ}

local notation "ν" => n+r*r

variable {g h : ℝ} {y₀ : ℕ → X} {Z : ℕ → Subvariety X}

theorem exists_flag_samples_of_mem (hs : M.Smooth) (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hg : h < g) (hc : ((5*(2+(ν+r*r)) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ y₀) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : ∀ᶠ a in (I : Filter ℕ), y₀ a ∈ (Z a : Set X)) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k) :
    ∃ (y : ℕ → X) (W : ℕ → Matrix (Fin (ν+r*r)) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin n) ℂ)
      (A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν)),
      Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      (∀ᶠ a in (I : Filter ℕ), y a ∈ (Z a : Set X)) ∧ Samples I u g (D.flagGraph ∘ y) W ∧
      LowMatrix I u (fun _ => flagRows A) ∧ D.KernelRows A ∧
      ∀ᶠ a in (I : Filter ℕ), systemAt (fun _ => flagRows A) (D.flagGraph ∘ y) a * W a = 0 ∧
        Q * (flagProjection n r * W a) = 1 ∧ Nonempty (M.ImmersedPlot (Z a) (y a) k) := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hp (y : X) : (flagProjection n r).mulVec (D.flagGraph y) = M.chart L.j y := by
    rw [mulVec_flagProjection,flagGraph_coords]
  obtain ⟨y,s,W,hy,_,hW,_,hw⟩ := ProjectiveModel.exists_samples_near hs hu hg hc ht hj D.flagGraph_analytic
    (M.near_of_forall x hp) hb hd
  obtain ⟨A,hA,h⟩ := D.exists_low_horizontal
  have hker : D.KernelRows A := h.mono fun _ h w hw hm h' hq s p C =>
    h.2 w hw hm h' hq s p C (FrameTuple.baseMatrix n r) (FrameTuple.mulVec_baseMatrix n r)
  let Q := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix s id
  refine ⟨y,W,Q,A,hy,hw.mono (fun _ h => h.1),hW,low_flagRows hu.2 (hA _ _ hu.2),hker,?_⟩
  have hv := D.graph_horizontal (h.mono fun _ h => h.1)
  filter_upwards [hw,hv.eventually_of_tendsto hy,D.flagGraph_analytic.near.eventually_of_tendsto hy] with a hw hv hf
  obtain ⟨B,hB⟩ := hw.2.2
  refine ⟨?_,?_,⟨B⟩⟩
  · change (flagRows A).map (eval (D.extendFrame (D.graph (y a)))) * W a = 0
    rw [eval_flagRows,base_extendFrame,Matrix.mul_assoc]
    exact hv k _ B s _ (D.project_graphBasis hf B hB)
  change ((1 : Matrix (Fin n) (Fin n) ℂ) * (flagProjection n r * W a)).submatrix s id = 1
  rw [Matrix.one_mul,hB.one]

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
