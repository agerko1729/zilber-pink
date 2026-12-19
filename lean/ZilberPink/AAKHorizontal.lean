import ZilberPink.AAKSamples
import ZilberPink.AAKPatch

/-!
# Simultaneous sampling of the horizontal comparison graph
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g h : ℝ} {b : ℕ → X} {Z : ℕ → Subvariety X}

/-- The same polynomial connection matrix works at the samples
and at the shifted graph centers. The latter need not lie on
the originally sampled subvarieties. -/
def KernelRows (A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r))) : Prop :=
  ∀ᶠ t in 𝓝 (0 : Vec d), ∀ (w : Vec n), L.q w = t → M.chart L.j (L.g t) = w →
    ∀ (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w) (s : Finset (Fin (n+r*r)))
      (p : PolyField (n+r*r)) (_ : Locus.Chart s p (D.lift w)),
      (D.frameChart h hq).Projects s p (FrameTuple.baseMatrix n r) →
        (D.frameChart h hq).AffineRows s p (A.map (eval (D.lift w))) (FrameTuple.baseMatrix n r)

theorem exists_horizontal_samples (hs : M.Smooth) (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hg : h < g) (hc : ((5*(2+(n+r*r)) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : M.BaseSamples I u h L.j Z b) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k) :
    ∃ (y : ℕ → X) (W : ℕ → Matrix (Fin (n+r*r)) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin n) ℂ)
      (A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r))),
      Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      (∀ i, Negligible I u h (fun a => M.chart L.j (b a) i - M.chart L.j (y a) i)) ∧
      M.BaseSamples I u g L.j Z y ∧ Samples I u g (D.graph ∘ y) W ∧
      LowMatrix I u (fun _ => A) ∧ D.KernelRows A ∧
      ∀ᶠ a in (I : Filter ℕ), systemAt (fun _ => A) (D.graph ∘ y) a * W a = 0 ∧
        Q * (FrameTuple.baseMatrix n r * W a) = 1 ∧
        ∃ B : M.ImmersedPlot (Z a) (y a) k, ∃ s, B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (W a) := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  obtain ⟨y,s,W,hy,he,hs',hb',hw⟩ := ProjectiveModel.exists_samples_near hs hu hg hc ht hj D.germAnalytic_graph
    (M.near_of_forall x D.graph_projection) (hb.mem.mono fun _ h => h.1) hd
  obtain ⟨A,hA,h⟩ := D.exists_low_horizontal
  have hker : D.KernelRows A := h.mono fun _ h w hw hm h' hq s p C =>
    h.2 w hw hm h' hq s p C (FrameTuple.baseMatrix n r) (FrameTuple.mulVec_baseMatrix n r)
  let Q := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix s id
  refine ⟨y,W,Q,A,hy,he,hb' hb,hs',hA _ _ hu.2,hker,?_⟩
  have hv := D.graph_horizontal (h.mono fun _ h => h.1)
  filter_upwards [hw,hv.eventually_of_tendsto hy] with a hw hv
  obtain ⟨B,hB⟩ := hw.2.2
  refine ⟨hv k _ B s (W a) hB,?_,B,s,hB⟩
  change ((1 : Matrix (Fin n) (Fin n) ℂ) * (FrameTuple.baseMatrix n r * W a)).submatrix s id = 1
  rw [Matrix.one_mul,hB.one]

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
