import ZilberPink.MovingSamplesMetric

/-!
# Conditional order test on an actual moving sheet

All velocities and the nearby affine prime can be chosen
after the sheet. Agreement with its transported marking
is required only on points of the sampled member.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b}

def WindowMarking.shrink (T : V.WindowMarking x W)
    (hu : Tendsto u (I : Filter ℕ) atTop) (hk : 0 < κ) (hg : κ < g) :
    V.WindowMarking x (W.shrink hu hk hg) where
  H := T.H
  m := T.m
  spec := by
    filter_upwards [T.spec,T.inner hu hk hg] with a ht hs
    exact ⟨fun t h => ht.1 _ (hs _ h).1,ht.2⟩

namespace WindowGraph

variable (H : V.WindowGraph W) (T : V.WindowMarking x W) {d : ℕ}

def Agrees : Prop :=
  ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ W.region a, W.f a t ∈ (Z a : Set X) →
    (frameValue H.S (H.G a t)).det ≠ 0 ∧ ∀ p, step V.label (frameValue H.S (H.G a t)) p = step V.label (T.H a t) p

omit [IrreducibleSpace X] in
theorem markedMetric (hk : 0 < κ) (hg : κ < g) (ha : H.Agrees T)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d)
    (D : H.Velocities g d) (R : D.Representative) : (H.data hu hd D R).MarkedMetric x (T.m+1) := by
  obtain ⟨s,hs,hs'⟩ := exists_between hg
  let F := W.shrink hu.2 hk hs
  filter_upwards [D.germ,D.base.mem,T.spec,T.inner hu.2 hk hs,ha,Sampling.sampleRadius_lt_fineRadius hu.2 (hk.trans hs) hs']
    with a hD hy hT hi ha hh
  let t := M.chart j (D.y a) ∘ W.π
  have h₀ : W.f a t = D.y a := hD.2.1
  have ht : t ∈ F.region a := F.mem_region (hD.2.2.1.trans_lt hh)
  have hc := (hT.1 t hD.1).2
  rw [h₀] at hc
  obtain ⟨γ,hγ⟩ := hc
  change ∃ γ : Path (M.point (D.y a)) (M.point x),
    (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^(T.m+1)) ∧
    (frameValue H.S (H.G a t)).det ≠ 0 ∧ ∀ p, step V.label (frameValue H.S (H.G a t)) p = step V.label (V.transportedFrame γ).val p
  refine ⟨γ,?_⟩
  rw [hγ]
  exact ⟨(hi _ ht).2,ha _ hD.1 (h₀.symm ▸ hy.1)⟩

def OrderTest (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d) : Prop :=
  ∀ D : H.Velocities g d, ∃ R : D.Representative, (H.data hu hd D R).Tested

theorem displaced {c k : ℕ} (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hcost : ∀ a, M.chartCost (Z a) ≤ u a) (hupper : ∀ᶠ a in (I : Filter ℕ), u a ≤ (M.chartCost (Z a))^k)
    (hb : M.BaseSamples I u c j Z b) (hM : M.StableOverAlgebraics) (hm : ∀ i, Moderate I u c (fun a => M.chart j (b a) i))
    (hk : c < κ) (hg : κ < g) (hc : ((5*(2+H.m):ℕ):ℝ) ≤ g) (he : ((H.e+1:ℕ):ℝ) ≤ g)
    (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = d)
    (ha : H.Agrees T) (hj : H.OrderTest hu hd) : V.HasDisplacedJets I Z c b := by
  have h₀ : 0 ≤ (c:ℝ) := Nat.cast_nonneg _
  obtain ⟨D,hD⟩ := H.exists_samples hb hM ⟨h₀,hu.2⟩ hm hk hg hc he hd
  obtain ⟨R,hR⟩ := hj D
  refine ⟨u,g,k,hu.1,hcost,hupper,H.data hu hd D R,hR,⟨x,T.m+1,H.markedMetric T (h₀.trans_lt hk) hg ha hu hd D R⟩,
    hb.mem.mono fun _ h => h.2,fun i => ?_⟩
  obtain ⟨s,hs,h⟩ := hD i
  refine ⟨s,hs,h.mono fun a h => h.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))⟩
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (hcost a)) (h₀.trans hs.le)

end WindowGraph
end
end ZilberPink.Coordinates.Variation
