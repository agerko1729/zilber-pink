import ZilberPink.GramVolumeGate

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open Energy.Hermitian RiemannCover GramField GramLeak FrameTaylor MeasureTheory CauchyGate
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] [Finite G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}

private theorem scaled_sqrt {a : ℝ} (ha : 0 ≤ a) (v : ℝ) : a*Real.sqrt v = Real.sqrt (a^2*v) := by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

/-- A single covering and hole suffice for the limit. Register
sizes, labels, lists, truncations and metrics may all vary. -/
theorem decay {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P)
    (A : ArithmeticFrame.Frame D h) {x : M.Ω} {V : Set M.Ω} (hV : V ∈ 𝓝 x)
    {α : Type} (f : Filter α) (a : α → ℝ) (r d l : α → ℕ)
    (ρ : ∀ i, G →* Equiv.Perm (Fin (r i))) (H : ∀ i, FlatMetric (flat D) (rep (ρ i)))
    (X : ∀ i, Frame (Fin (r i))) (s t : ∀ i, List (Step M (Fin (r i))))
    (hs : ∀ᶠ i in f, 0 ≤ a i ∧ 0 < r i ∧ 0 < d i ∧ IntegrableOn (H i).baseDensity (flat D).base ∧
      (∀ z ∈ V, (H i).value z = metric (X i)) ∧
      (∀ b ∈ s i, admitted K (ρ i) b) ∧ (∀ b ∈ t i, admitted K (ρ i) b))
    (hm : Tendsto (fun i => a i * ((1+max (s i).length (t i).length:ℕ) * (1+d i+l i:ℕ))) f (𝓝 0))
    (he : Tendsto (fun i => a i^2 * ((H i).total (flat D).base/r i)) f (𝓝 0)) :
    let U := fun i => gate (product A (ρ i) (d i) (l i) (s i)) (product A (ρ i) (d i) (l i) (t i))
    let Z := fun i => double (copies (d i) (X i))
    Tendsto (fun i => a i*leak (U i) (Z i) (Z i)/(2*(d i:ℝ)*r i)) f (𝓝 0) ∧
      Tendsto (fun i => a i*leak (U i)⁻¹ (Z i) (Z i)/(2*(d i:ℝ)*r i)) f (𝓝 0) := by
  obtain ⟨C,hC,hc⟩ := energy_gate hK hP
  obtain ⟨B,hB,hb⟩ := hc n M G D h A
  obtain ⟨L,hL,h₀⟩ := hb x V hV
  let U := fun i => gate (product A (ρ i) (d i) (l i) (s i)) (product A (ρ i) (d i) (l i) (t i))
  let Z := fun i => double (copies (d i) (X i))
  let k := fun i => max (s i).length (t i).length
  let u := fun i => (H i).total (flat D).base/r i
  have hlim : Tendsto (fun i => L*Real.sqrt (a i^2*u i) +
      a i*((1+k i:ℕ)*(1+d i+l i:ℕ))*(B+12*C)) f (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,zero_mul,add_zero] using
      (he.sqrt.const_mul L).add (hm.mul_const (B+12*C))
  have hU : Tendsto (fun i => a i*leak (U i) (Z i) (Z i)/(2*(d i:ℝ)*r i)) f (𝓝 0) := by
    refine squeeze_zero' (hs.mono fun i hi => div_nonneg (mul_nonneg hi.1 (leak_nonneg ..)) (by positivity)) ?_ hlim
    filter_upwards [hs] with i hi
    obtain ⟨ha,hr,hd,hI,hX,hs',ht⟩ := hi
    have hp : 0 < 2*(d i:ℝ)*r i := by positivity
    have hv := (h₀ (r i) (ρ i) (H i) hI (X i) hX (s i) (t i) hs' ht (d i) (l i)).2
    have hstep : leak (U i) (Z i) (Z i)/(2*(d i:ℝ)*r i) ≤
        L*Real.sqrt (u i) + (1+(k i:ℝ))*B + 3*k i*(4*(d i:ℝ)+2*(l i:ℝ))*C :=
      (div_le_iff₀ hp).mpr (hv.trans_eq (mul_comm _ _))
    rw [mul_div_assoc,← scaled_sqrt ha]
    refine (mul_le_mul_of_nonneg_left hstep ha).trans ?_
    have hc : 0 ≤ a i*((1+(k i:ℝ))*((d i:ℝ)+(l i:ℝ))*B+
      (12*(1+(d i:ℝ)+(l i:ℝ))+(k i:ℝ)*(12+6*(l i:ℝ)))*C) := by positivity
    push_cast
    linarith only [hc]
  refine ⟨hU,hU.congr' (.of_forall fun i => ?_)⟩
  change _ = a i * leak (U i)⁻¹ (Z i) (Z i) / _
  rw [leak_inv _ _ (det_gate ..)]

end
end ZilberPink.GramVolume
