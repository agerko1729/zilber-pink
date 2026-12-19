import ZilberPink.ZLExact
import ZilberPink.ZLFrame
import ZilberPink.PrecisionFlagTests

/-!
# Constructing a precision input from affine frame data

The implicit charts and tangent equations are conclusions.
Sampling, the graph representative, the horizontal form,
the Lie comparison and the reference heights are inputs.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r m k b s : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z Y : ℕ → Subvariety X}
    {x z : ℕ → Vec m} {v : ℕ → Matrix (Fin m) (Fin k) ℂ}
    {P : ℕ → Matrix (Fin s) (Fin m) ℂ} {Q : ℕ → Matrix (Fin k) (Fin s) ℂ}
    {A : ℕ → Matrix (Fin b) (Fin m) (JetRing m)}

/-- The frame expression need only agree on the zero locus of the selected rows. -/
theorem precisionInput_of_affine (hu : Tendsto u (L : Filter ℕ) atTop)
    (hd : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = k)
    (hs : Samples L u g x v) (hc : ∀ i, Negligible L u g (fun a => x a i - z a i))
    (hg : Gap L u g z) (hP : ∀ i j, Moderate L u g (fun a => P a i j))
    (hQ : ∀ i j, Moderate L u g (fun a => Q a i j))
    (hi : ∀ᶠ a in (L : Filter ℕ), Q a * (P a * v a) = 1)
    (hA : LowMatrix L u A) (hz : ∀ᶠ a in (L : Filter ℕ), systemAt A x a * v a = 0)
    (N : Locus.MaximalSystem L u z) (F : ∀ a, V.FrameChart (z a))
    (hy : ∀ a, (F a).LandsOn N.s (N.p a) (Y a))
    (hl : ∀ᶠ a in (L : Filter ℕ), (F a).AffineLifts N.s (N.p a) (Y a))
    (hr : ∀ᶠ a in (L : Filter ℕ), (F a).AffineRows N.s (N.p a) (systemAt A z a) (P a))
    {Q' : ℕ → Matrix (Fin r) (Fin r) ℚ} {B : ℕ → Mat r}
    (hB : ∀ a, Polarized V.weight V.label (Q' a) (B a))
    (ht : ∀ᶠ a in (L : Filter ℕ), pointBasisHeight V.weight V.label (B a) ≤ u a)
    (hb : ∀ᶠ a in (L : Filter ℕ), Filtered.rank (parabolicSpace V.label (B a))
      (lieSpace (rational_pointGroup V.weight V.label (B a) (hB a).basis)) ≤ V.data.a (Z a))
    (S : Fin r × Fin r → MvPolynomial (Fin m) ℤ)
    (hx : ∀ᶠ a in (L : Filter ℕ), frameValue S (x a) ∈
      arithmeticFrameClosure (orbitFrames V.label (pointGroup V.weight V.label (B a)) (B a)))
    (hF : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ y in 𝓝 (z a),
      (∀ i ∈ N.s, MvPolynomial.eval y (N.p a i) = 0) →
        frameValue S y = ((F a).θ y)⁻¹ * (F a).S ((F a).π y)) :
    Nonempty (V.PrecisionInput L u g Z Y) := by
  let q := fun a => (F a).onLocus (N.chart a) (hy a)
  let c : ∀ a, Vec (q a).t → Vec m := fun a => (N.chart a).c
  have he : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0, frameValue S (c a t) = (q a).flagFrame t := by
    filter_upwards [hF,N.system.zero] with a ha hzero
    let C := N.chart a
    have hcont : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
    filter_upwards [hcont.eventually ha,C.equation] with t ht hh
    apply ht
    intro i hi
    have hv := (Locus.range_directions _ _).mp ⟨t,rfl⟩ i hi
    simpa only [Pi.add_apply,Locus.values,hzero i hi,hv,add_zero] using congrFun hh i
  obtain ⟨E,hE,hv,hf⟩ := V.precision_tests_of_pointBasisHeight hB q (Fin m) c S x hu ht hb hx he
  refine ⟨⟨k,hd,m,m+b,s,x,z,v,hs,hc,hg,q,c,?_,N.exactLocus hu,E,hE,hv,hf,?_,
    N.rows A,N.low_rows hu hA,N.sample_rows hz,P,Q,hP,hQ,hi,?_⟩⟩
  · exact .of_forall fun a => ⟨(N.chart a).center,(N.chart a).analytic,(N.chart a).immersed⟩
  · exact hl.mono fun a ha => (F a).lifts_onLocus (N.chart a) (hy a) ha
  exact hr.mono fun a ha => FrameChart.kernel_onLocus N (F a) (N.chart a) (hy a) ha

end
end ZilberPink.Coordinates.Variation
