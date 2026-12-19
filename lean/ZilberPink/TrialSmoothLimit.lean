import ZilberPink.TrialSmoothMetric

/-!
# Continuous convergence of each directional derivative in a sheet
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)
variable {D : Set ℂ} (B : Plateau D X.base)

variable {ι : Type} {l : Filter ι}

theorem apply_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ι → ℂ →L[ℝ] E} {a : ℂ →L[ℝ] E} {v : ι → ℂ} {w : ℂ}
    (ha : Tendsto A l (𝓝 a)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun t => A t (v t)) l (𝓝 (a w)) :=
  (show Continuous (fun p : (ℂ →L[ℝ] E) × ℂ => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hv)

private theorem vel_limit {M K V W : ι → Mat r} {a b : ι → ℝ} {m v : Mat r} {s t : ℝ}
    (ha : Tendsto a l (𝓝 s)) (hb : Tendsto b l (𝓝 t)) (hm : Tendsto M l (𝓝 m))
    (hk : Tendsto K l (𝓝 m)) (hv : Tendsto V l (𝓝 v)) (hw : Tendsto W l (𝓝 v)) :
    Tendsto (fun i => blendVel (a i) (b i) (M i) (K i) (V i) (W i)) l (𝓝 v) := by
  have hh := (ha.smul hv).add (((tendsto_const_nhds (x := (1:ℝ))).sub ha).smul hw)
  have he : s • v + (1-s) • v + t • (m-m) = v := by rw [← add_smul]; simp
  have h := hh.add (hb.smul (hm.sub hk))
  rw [he] at h
  exact h

variable (L : Sheet X) {n : ι → ℕ} {y v : ι → ℂ} {z w : ℂ}

private theorem approx_germ (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) (hz : z ∈ L.region) :
    ∀ᶠ t in l, (approx H B (n t)).value ∘ L.lift =ᶠ[𝓝 (y t)]
      blendField B.f (mean H (n t) ∘ L.lift) (H.value ∘ L.lift) := by
  filter_upwards [hn.eventually (ready H B),hy.eventually (L.open_region.eventually_mem hz)] with t h h'
  rw [approx_value H B h]
  exact germ H B _ L h'

private theorem slide {E : Type} [TopologicalSpace E] {u : ℕ → ℂ → E} {c : E}
    (hu : Tendsto (fun p : ℕ × ℂ => u p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 c))
    (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun t => u (n t) (y t)) l (𝓝 c) := hu.comp (hn.prodMk hy)

private theorem mean_value_limit (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) (hz : z ∈ L.region) :
    Tendsto (fun t => mean H (n t) (L.lift (y t))) l (𝓝 (H.value (L.lift z))) :=
  slide (u := fun k x => mean H k (L.lift x)) (mean_limit H L hz).1 hn hy

private theorem mean_dir_limit (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z))
    (hv : Tendsto v l (𝓝 w)) (hz : z ∈ L.region) :
    Tendsto (fun t => fderiv ℝ (mean H (n t) ∘ L.lift) (y t) (v t)) l
      (𝓝 (fderiv ℝ (H.value ∘ L.lift) z w)) :=
  apply_limit (slide (u := fun k x => fderiv ℝ (mean H k ∘ L.lift) x) (mean_limit H L hz).2 hn hy) hv

private theorem value_limit (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) (hz : z ∈ L.region) :
    Tendsto (fun t => (approx H B (n t)).value (L.lift (y t))) l (𝓝 (H.value (L.lift z))) := by
  let M := fun t => mean H (n t) ∘ L.lift
  let K := H.value ∘ L.lift
  have hc : ContDiff ℝ 1 B.f := B.smooth.of_le (by simp)
  have hk := sheet_smooth H L hz
  have hm := mean_value_limit H L hn hy hz
  have hs := hk.continuousAt.tendsto.comp hy
  have ha := (hc.continuous.tendsto z).comp hy
  have hb := (tendsto_const_nhds (x := (1:ℝ))).sub ha
  have he := approx_germ H B L hn hy hz
  have h₀ (V : Mat r) : B.f z • V + (1 - B.f z) • V = V := by rw [← add_smul]; simp
  have h : Tendsto (fun t => blendField B.f (M t) K (y t)) l (𝓝 (K z)) := by
    rw [← h₀ (K z)]
    exact (ha.smul hm).add (hb.smul hs)
  exact h.congr' (he.mono fun t h => h.eq_of_nhds.symm)

private def dir (u : ℕ) (x d : ℂ) :=
  blendVel (B.f x) (fderiv ℝ B.f x d) (mean H u (L.lift x)) (H.value (L.lift x))
    (fderiv ℝ (mean H u ∘ L.lift) x d) (fderiv ℝ (H.value ∘ L.lift) x d)

private theorem dir_eq (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) (hz : z ∈ L.region) :
    ∀ᶠ t in l, dir H B L (n t) (y t) (v t) =
      fderiv ℝ ((approx H B (n t)).value ∘ L.lift) (y t) (v t) := by
  have he := approx_germ H B L hn hy hz
  have ht := hn.prodMk hy
  have hc : ContDiff ℝ 1 B.f := B.smooth.of_le (by simp)
  filter_upwards [he,ht.eventually (mean_smooth H L hz),hy.eventually (L.open_region.eventually_mem hz)]
    with t he hM hL
  rw [he.fderiv_eq]
  exact (derivativeBlend (H := mean H (n t) ∘ L.lift) (hM.at.of_le (by simp))
    (sheet_smooth H L hL) hc.contDiffAt (v t)).symm

private theorem velocity_limit (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z))
    (hv : Tendsto v l (𝓝 w)) (hz : z ∈ L.region) :
    Tendsto (fun t => dir H B L (n t) (y t) (v t)) l
      (𝓝 (fderiv ℝ (H.value ∘ L.lift) z w)) := by
  have hc : ContDiff ℝ 1 B.f := B.smooth.of_le (by simp)
  have hk := sheet_smooth H L hz
  have hm := mean_value_limit H L hn hy hz
  have hs := hk.continuousAt.tendsto.comp hy
  have ha := (hc.continuous.tendsto z).comp hy
  have hM := mean_dir_limit H L hn hy hv hz
  have hK := apply_limit ((hk.continuousAt_fderiv one_ne_zero).tendsto.comp hy) hv
  have hf := apply_limit (((hc.continuous_fderiv one_ne_zero).tendsto z).comp hy) hv
  exact vel_limit ha hf hm hs hM hK

theorem approx_limit (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z))
    (hv : Tendsto v l (𝓝 w)) (hz : z ∈ L.region) :
    Tendsto (fun t => (approx H B (n t)).value (L.lift (y t))) l (𝓝 (H.value (L.lift z))) ∧
    Tendsto (fun t => fderiv ℝ ((approx H B (n t)).value ∘ L.lift) (y t) (v t)) l
      (𝓝 (fderiv ℝ (H.value ∘ L.lift) z w)) := by
  exact ⟨value_limit H B L hn hy hz,
    (velocity_limit H B L hn hy hv hz).congr' (dir_eq H B L hn hy hz)⟩

end
end ZilberPink.Energy.TrialSmooth
