import ZilberPink.RegionDepthPacket
import ZilberPink.BandRegionPackets

/-!
# A single fine return disk, independent of the representation
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover RealSampling

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}

def ReturnDisk (k : ℕ) (ε τ : ℝ) (Q : Finset (JetRing ((n+1)+(n+1)))) (z : Vec (n+1)) : Prop :=
  ∃ (d : ℕ) (_ : d = 1) (j : Fin d ↪ Fin (n+1)) (t₀ : Vec d) (R : ℝ)
    (F : Vec d → Vec (n+1)), R = Real.exp (-(k:ℝ)*Real.log k) ∧
    let D := ball t₀ R
    AnalyticOnNhd ℂ F D ∧ (∀ s ∈ D, ∀ t ∈ D, dist (F s) (F t) ≤ 2 * dist s t) ∧
    (∀ t ∈ D, F t ∘ j = t ∧ JoinedIn (G.planeModel.F.affine ∩ Locus.positive Q) z (F t) ∧
      closedBall (F t) (Real.exp (-((k:ℝ)^τ))) ⊆ Locus.positive Q) ∧
    ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
      (ρ : M.LoopCompletion x →* H), Continuous ρ → (Nat.card ρ.range:ℝ) ≤ (k:ℝ)^ε →
      ∃ (K : hG.KernelAt hx ρ) (J : CoeffField) (_ : NumberField J) (f : C(D,K.cover.base)),
        Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J : ℝ) ≤ (k:ℝ)^ε⁻¹ ∧ (∀ t, (f t).val = F t.val) ∧
        ∀ (p : DiskObstruction.ZPoly d), p ≠ 0 → ∀ i : K.cover.Labels f,
          K.PacketBound f i J (D ∩ principal p) ((k:ℝ)^ε) ((k:ℝ)^(1-ε))

include hG hx in
theorem eventually_returnDisk (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ G.planeModel.F.affine ∩ Locus.positive (Q a))
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (I : Filter ℕ), ∀ ξ : ℝ, 0 < ξ → ξ ≤ ε → hG.ReturnDisk hx (u a) ξ τ (Q a) (y a) := by
  obtain ⟨W⟩ := exists_maximalSystem hu y
  obtain ⟨z,N,c,_,_,hc,hd,j,_,h⟩ := hG.curve_region_packets hx W hu hQ hy
  obtain ⟨ε,η,δ,he,hh,hδ,h⟩ := h 1 zero_lt_one
  refine ⟨min ε (min η δ⁻¹),lt_min he (lt_min hh (inv_pos.mpr hδ)),?_⟩
  filter_upwards [h,hu.eventually (eventually_ge_atTop 1),(subpower_iff_rpow hu).mp hc τ hτ] with a h h₁ hc ξ hξ hb
  obtain ⟨F⟩ := h.1
  let D := ball (z a ∘ j) (fineRadius u 1 a)
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr h₁
  have hR : fineRadius u 1 a = Real.exp (-(u a:ℝ)*Real.log (u a)) := by
    simp only [fineRadius,fineScale,Real.rpow_one]
  obtain ⟨hξε,hξη,hξδ⟩ : ξ ≤ ε ∧ ξ ≤ η ∧ ξ ≤ δ⁻¹ := by simpa only [le_min_iff] using hb
  refine ⟨_,hd,j,_,_,F.lift,hR,F.analytic,?_,?_,?_⟩
  · intro s hs t ht
    have h : (dimension N.s:ℝ) = 1 := by rw [hd,Nat.cast_one]
    simpa only [h,mul_one] using F.lipschitz s hs t ht
  · intro t ht
    obtain ⟨hp,hr,_⟩ := h.2.1 F ht
    exact ⟨F.projects t ht,hp,(closedBall_subset_closedBall (Real.exp_le_exp.mpr (neg_le_neg hc))).trans hr⟩
  intro H _ _ _ _ ρ hρ hb
  obtain ⟨K,J,hJ,h₁,h₂,h₃,h⟩ := h.2.2 H ρ hρ (hb.trans (Real.rpow_le_rpow_of_exponent_le hu' hξη))
  obtain ⟨hv,h⟩ := h F
  have hδξ : δ ≤ ξ⁻¹ := by
    rw [← inv_inv δ]
    exact inv_anti₀ hξ hξδ
  refine ⟨K,J,hJ,F.chart K.cover hv,h₁,h₂,h₃.trans (Real.rpow_le_rpow_of_exponent_le hu' hδξ),fun _ => rfl,?_⟩
  intro p hp i
  have h' : K.PacketBound (F.chart K.cover hv) i J (D ∩ principal p) (fineScale u ε a) ((fineScale u 1 a)^(1-ε)) :=
    h p hp i
  refine h'.weaken (Real.rpow_le_rpow_of_exponent_le hu' hξε) ?_
  rw [fineScale,Real.rpow_one]
  exact Real.rpow_le_rpow_of_exponent_le hu' (sub_le_sub_left hξε 1)

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
