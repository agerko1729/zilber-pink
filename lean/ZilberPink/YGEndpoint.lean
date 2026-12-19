import ZilberPink.YGChain
import ZilberPink.Energy.Arc

/-!
# Energy of the endpoint at the common cutoff

Apply the covering estimates at one scale. The short
lifted path cannot double its starting energy. If low
energy distinguishes the lift inside a finite sheet,
the endpoint coincides with the start.
-/

namespace ZilberPink.Energy.PathDisks

open Set MeasureTheory Function

variable {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {U B : Set ℂ} {π : Ω → U} {μ ν : Measure Ω} {e : Ω → ℝ} {ψ ρ : ℂ → ℝ}
  {c : Constants} {b : Parameters} {d : ℕ} {K C V L s t : ℝ} {γ : ℝ → Ω}

theorem no_doubling (D : PathDisks s t) (ho : IsOpen U) (hc : IsCoveringMap π)
    (ha : (PlaneAtlas.ofCovering ho hc).EuclideanArea μ) (he : (PlaneAtlas.ofCovering ho hc).Regular e)
    (hp : ∀ x, 0 < e x) (hd : (PlaneAtlas.ofCovering ho hc).GradientBound μ e ρ)
    (hf : (PlaneAtlas.ofCovering ho hc).WeakFlux e ν) (hcut : PlanarCutoff U B ψ ρ b.p K C V)
    (hcount : (PlaneAtlas.ofCovering ho hc).LowFibers e B (2*K) d) (hdegree : (d:ℝ) ≤ b.d)
    (hK : K = c.multiplier*b.X) (hL : ∀ x, |deriv (Cutoff.energy K) x| ≤ L)
    (hu : max C (2*V*L) ≤ c.upper) (hr : (16:ℝ)*8 = c.step)
    (hst : s ≤ t) (hγ : ContinuousOn γ (Icc s t)) (hπ : ∀ a ∈ Icc s t, (π (γ a)).val = (D.D a).center)
    (hdom : ∀ a ∈ Icc s t, (D.D a).region ⊆ U)
    (hone : ∀ a ∈ Icc s t, ∀ z ∈ (D.D a).region, ψ z = 1)
    (hsmall : ∀ a ∈ Icc s t, ∀ z ∈ (D.D a).region, ρ z * (D.D a).radius ≤ Real.log 2 / 8)
    (hstart : e (γ s) = b.E) (hn : 3*D.cost t+2 ≤ c.count*b.d*b.p*b.K) :
    e (γ t) < 2*b.E := by
  have hk : 1+8*b.E ≤ K := by
    rw [hK]
    have h : 1 ≤ c.multiplier := le_max_left _ _
    exact b.X_bounds.2.trans (le_mul_of_one_le_left (zero_le_one.trans b.X_one_le) h)
  have hpos : 0 < K := by linarith [b.hE]
  by_contra! hh
  obtain ⟨x,y,hx,hxy,hy,h₀,h₁,hb⟩ := band_subarc hst (he.continuous.comp_continuousOn hγ)
    hstart hh (by linarith [b.hE])
  have hi := Icc_subset_Icc hx hy
  obtain ⟨w,hsize,⟨m⟩⟩ := D.chain_on_covering ho hc ha he hp hd hf hcut hcount (by linarith) hL
    hx hxy.le hy (hγ.mono hi) (fun a h => hπ a (hi h)) (fun a h => hdom a (hi h))
    (fun a h => hone a (hi h)) (fun a h => hsmall a (hi h)) h₀ h₁ hb hn
  have hP := zero_le_one.trans b.hp
  have hmax : (∫ y, w.test y ∂w.lap) ≤ c.upper*b.d*b.p*(K⁻¹+K⁻¹) := by
    have hu' := c.upper_pos
    calc
      _ ≤ max C (2*V*L)*((d:ℝ)*b.p)*(K⁻¹+K⁻¹) :=
        m.mass_upper (by positivity) hpos hpos ((abs_nonneg _).trans (hL 0))
      _ ≤ c.upper*(b.d*b.p)*(K⁻¹+K⁻¹) := by gcongr
      _ = _ := by ring
  have hw : ∃ S : DiskChain b.E (∫ y, w.test y ∂w.lap) c.step,
      (S.last+1 : ℕ) ≤ c.count*b.d*b.p*b.K := by
    rw [← hr]
    exact ⟨w.chain b.hE (by norm_num),hsize⟩
  obtain ⟨S,hS⟩ := hw
  have h := branch_obstruction c b S hS hmax
  rw [hK] at h
  exact (obstruction_fails c b).not_ge h

theorem endpoint_eq (D : PathDisks s t) (ho : IsOpen U) (hc : IsCoveringMap π)
    (ha : (PlaneAtlas.ofCovering ho hc).EuclideanArea μ) (he : (PlaneAtlas.ofCovering ho hc).Regular e)
    (hp : ∀ x, 0 < e x) (hd : (PlaneAtlas.ofCovering ho hc).GradientBound μ e ρ)
    (hf : (PlaneAtlas.ofCovering ho hc).WeakFlux e ν) (hcut : PlanarCutoff U B ψ ρ b.p K C V)
    (hcount : (PlaneAtlas.ofCovering ho hc).LowFibers e B (2*K) d) (hdegree : (d:ℝ) ≤ b.d)
    (hK : K = c.multiplier*b.X) (hL : ∀ x, |deriv (Cutoff.energy K) x| ≤ L)
    (hu : max C (2*V*L) ≤ c.upper) (hr : (16:ℝ)*8 = c.step)
    (hst : s ≤ t) (hγ : ContinuousOn γ (Icc s t)) (hπ : ∀ a ∈ Icc s t, (π (γ a)).val = (D.D a).center)
    (hdom : ∀ a ∈ Icc s t, (D.D a).region ⊆ U)
    (hone : ∀ a ∈ Icc s t, ∀ z ∈ (D.D a).region, ψ z = 1)
    (hsmall : ∀ a ∈ Icc s t, ∀ z ∈ (D.D a).region, ρ z * (D.D a).radius ≤ Real.log 2 / 8)
    (hstart : e (γ s) = b.E) (hn : 3*D.cost t+2 ≤ c.count*b.d*b.p*b.K)
    {Y : Type*} {proj : Ω → Y} (hl : proj (γ s) = proj (γ t))
    (hi : {x | proj x = proj (γ s) ∧ e x ≤ 2*K}.Subsingleton) : γ t = γ s := by
  have h := D.no_doubling ho hc ha he hp hd hf hcut hcount hdegree hK hL hu hr hst hγ hπ hdom hone hsmall hstart hn
  have hk : 1+8*b.E ≤ K := by
    rw [hK]
    have hm : 1 ≤ c.multiplier := le_max_left _ _
    exact b.X_bounds.2.trans (le_mul_of_one_le_left (zero_le_one.trans b.X_one_le) hm)
  exact hi ⟨hl.symm,by linarith [b.hE]⟩ ⟨rfl,by linarith [b.hE]⟩

end ZilberPink.Energy.PathDisks
