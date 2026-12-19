import ZilberPink.TrialSmoothLimit

/-!
# Directional energies vary continuously with the point and the direction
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

private theorem cartan_limit {h v : ι → Mat r} {a b : Mat r} (hp : a.PosDef)
    (hh : Tendsto h l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => cartanSq (h i) (v i)) l (𝓝 (cartanSq a b)) := by
  have hi : ContinuousAt Inv.inv a := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (unitdet hp).ne_zero
  have hj : Tendsto (fun i => (h i)⁻¹) l (𝓝 a⁻¹) := hi.tendsto.comp hh
  have hc : Continuous (fun p : Mat r => pᴴ) := continuous_id.matrix_conjTranspose
  have hd : Continuous (fun p : Mat r => p.trace.re) :=
    Complex.continuous_re.comp continuous_id.matrix_trace
  exact hd.continuousAt.tendsto.comp
    (((hj.mul hv).mul hj).mul (hc.continuousAt.tendsto.comp hv))

def cost (L : Sheet X) (z w : ℂ) := cartanSq (H.value (L.lift z)) (fderiv ℝ (H.value ∘ L.lift) z w)

theorem cost_limit (L : Sheet X) {n : ι → ℕ} {y v : ι → ℂ} {z w : ℂ}
    (hn : Tendsto n l atTop) (hy : Tendsto y l (𝓝 z)) (hv : Tendsto v l (𝓝 w)) (hz : z ∈ L.region) :
    Tendsto (fun t => cost (approx H B (n t)) L (y t) (v t) - cost H L (y t) (v t)) l (𝓝 0) := by
  obtain ⟨hh,hd⟩ := approx_limit H B L hn hy hv hz
  have hm := sheet_smooth H L hz

  have hp := H.pos (L.lift z)
  have h₁ : Tendsto (fun t => cost H L (y t) (v t)) l (𝓝 (cost H L z w)) :=
    cartan_limit hp (hm.continuousAt.tendsto.comp hy)
      (apply_limit ((hm.continuousAt_fderiv one_ne_zero).tendsto.comp hy) hv)
  have h₂ : Tendsto (fun t => cost (approx H B (n t)) L (y t) (v t)) l (𝓝 (cost H L z w)) :=
    cartan_limit hp hh hd
  simpa only [sub_self] using h₂.sub h₁

private theorem uniform_direction {g : ℕ → ℂ → ℂ → ℝ} {ε : ℝ} {z : ℂ} (he : 0 < ε)
    (h : ∀ w : ℂ, Tendsto (fun p : (ℕ × ℂ) × ℂ => g p.1.1 p.1.2 p.2)
      ((atTop ×ˢ 𝓝 z) ×ˢ 𝓝 w) (𝓝 0)) :
    ∀ᶠ p in atTop ×ˢ 𝓝 z, ∀ w ∈ closedBall (0 : ℂ) 2, g p.1 p.2 w ≤ ε := by
  let T := {v : (ℕ × ℂ) × ℂ | g v.1.1 v.1.2 v.2 ≤ ε}
  have hh (w : ℂ) : T ∈ (atTop ×ˢ 𝓝 z) ×ˢ 𝓝 w := (h w).eventually_le_const he
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp
    ((isCompact_closedBall (0 : ℂ) 2).mem_prod_nhdsSet_of_forall (fun w _ => hh w))
  filter_upwards [hU] with a ha w hw
  exact hUV (show (a,w) ∈ U ×ˢ V from ⟨ha,subset_of_mem_nhdsSet hV hw⟩)

theorem cost_uniform {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ X.base) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ K, ∃ L : Sheet X, z ∈ L.region ∧
      ∀ w ∈ closedBall (0 : ℂ) 2, cost (approx H B n) L z w - cost H L z w ≤ ε := by
  apply uniform_on hc
  intro z hz
  obtain ⟨p,hp⟩ := X.onto ⟨z,hk hz⟩
  obtain ⟨L,hL,_⟩ := exists_sheet_at (X := X) p
  have hl : z ∈ L.region := (show X.z p = z from congrArg Subtype.val hp) ▸ hL
  let g := fun n y v => cost (approx H B n) L y v - cost H L y v
  have hh (w : ℂ) : Tendsto (fun p : (ℕ × ℂ) × ℂ => g p.1.1 p.1.2 p.2)
      ((atTop ×ˢ 𝓝 z) ×ˢ 𝓝 w) (𝓝 0) := by
    let l := ((atTop : Filter ℕ) ×ˢ 𝓝 z) ×ˢ 𝓝 w
    have hn : Tendsto (fun p => p.1.1) l atTop := tendsto_fst.comp tendsto_fst
    have hy : Tendsto (fun p => p.1.2) l (𝓝 z) := tendsto_snd.comp tendsto_fst
    have hv : Tendsto (fun p => p.2) l (𝓝 w) := tendsto_snd
    exact cost_limit H B L hn hy hv hl

  filter_upwards [uniform_direction he hh,tendsto_snd.eventually (L.open_region.eventually_mem hl)] with a ha hb
  exact ⟨L,hb,ha⟩

end
end ZilberPink.Energy.TrialSmooth
