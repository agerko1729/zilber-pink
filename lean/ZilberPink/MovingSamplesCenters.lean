import ZilberPink.PointMotionStrip

/-!
# Polynomial metric bounds at moderate separated centers
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel

theorem exists_base_diagonal (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hb : M.BaseSamples I u g j Z b)
    (hm : ∀ i, Moderate I u g (fun a => M.chart j (b a) i)) :
    ∃ d : ℕ, ∀ᶠ a in (I : Filter ℕ), ∃ γ : Path (M.point (b a)) (M.point x),
      ∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^d := by
  classical
  obtain ⟨U,hU⟩ := M.hasBoundaryAtlas
  have hy : ∀ᶠ a in (I : Filter ℕ), ∃ D : U, b a ∈ D.val.covered := .of_forall fun a => by
    obtain ⟨D,hD,h⟩ := hU (b a)
    exact ⟨⟨D,hD⟩,h⟩
  obtain ⟨D,hy⟩ := Ultrafilter.eventually_exists_iff.mp hy
  obtain ⟨S,R,k,hR,hS⟩ := D.val.exists_sector hs hM x
  obtain ⟨C,N,_,hc⟩ := V.sector_diagonal hs S
  obtain ⟨B,hB⟩ := exists_nat_ge (2+2*R)
  obtain ⟨c,hg⟩ := exists_nat_ge g
  have hv : M.BaseSamples I u c j Z b :=
    hb.move hu hg hm hb.mem (fun _ => by simpa only [sub_self] using negligible_zero I u g)
  have ht := hv.fixed_separation hu.2 (fun i s hs => hm i s (hg.trans_lt hs)) k
  refine ⟨(c+2)*N+1,?_⟩
  filter_upwards [hy,ht,hu.2.eventually (eventually_ge_atTop B),hu.2.eventually (eventually_ge_atTop C)] with a hy ht hh hu
  obtain ⟨p,z,γ,he,hz,hr⟩ := hS (b a) hy
  have hn := ht.sector_depth (by positivity) hR zero_lt_one (fun i => zero_le_one.trans (hz i)) (hr _ le_rfl)
  let t : ℝ := u a
  have hbig : 2+2*R ≤ t := hB.trans (Nat.cast_le.mpr hh)
  have ht' : 1 ≤ t := by linarith only [hbig,hR]
  change ‖z‖ ≤ R + (t^(c+1)+R)/1 at hn
  have hr' : 1+‖z‖ ≤ t^(c+2) := by
    calc
      _ ≤ 1+2*R + t^(c+1) := by linarith only [hn]
      _ ≤ (1+2*R)*t^(c+1) + t^(c+1) := add_le_add_left
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht')) _
      _ = t^(c+1)*(2+2*R) := by ring
      _ ≤ t^(c+1)*t := mul_le_mul_of_nonneg_left hbig (by positivity)
      _ = _ := (pow_succ t (c+1)).symm
  refine ⟨γ,fun i => ?_⟩
  rw [pow_succ,pow_mul,mul_comm]
  exact (hc _ _ hz _ _ he i).trans (mul_le_mul (Nat.cast_le.mpr hu)
    (pow_le_pow_left₀ (by positivity) hr' _) (by positivity) (Nat.cast_nonneg _))

end
end ZilberPink.Coordinates.Variation
