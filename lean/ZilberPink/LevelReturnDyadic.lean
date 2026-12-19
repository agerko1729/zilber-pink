import ZilberPink.LevelReturnSaving
import ZilberPink.LevelReturnDimension

/-!
# Returns at all sufficiently small logarithmic dyadic levels

For the tuple of curve coordinates itself, the quantitative data needed
are moderation and the gap condition. Extra coordinates are also
allowed if the projection on the low locus has isolated fibers at
the centers. There is no assumption of arithmetic trace finiteness.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {m : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {y : ℕ → Vec m}
    (N : MaximalSystem I u y) (ι : Fin (n+1) → Fin m)
variable {g : ℝ}

private theorem level_size (r l u : ℕ) {η : ℝ} (hu : 1 ≤ u)
    (h : (l:ℝ)*r^2*Real.log 2 ≤ η*Real.log u) : ((2^(l*r^2):ℕ):ℝ) ≤ (u:ℝ)^η := by
  have hp : (0:ℝ) < u := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hu)
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  push_cast
  linarith only [h]

include hG hx in
theorem curve_dyadic_packets (hy : ∀ᶠ a in (I : Filter ℕ), y a ∘ ι ∈ G.planeModel.F.affine)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u g (fun a => y a i)) (hg : Gap I u g y)
    (hi : N.IsolatedUnder ι) :
    ∃ (f : JetRing m) (j : Fin (dimension N.s) ↪ Fin m), IndependentResidue I u g (fun a => y a ∘ j) ∧
      ∀ κ > g, ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
        Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
        ∀ (r : ℕ) (V : Variation M r) (l : ℕ), (l:ℝ)*r^2*Real.log 2 ≤ η*Real.log (u a) →
          ∃ (K : hG.KernelAt hx (matrices (V.integerPiMatrices x) l)) (J : CoeffField) (_ : NumberField J),
            Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J:ℝ) ≤ fineScale u δ a ∧
            N.LevelPackets ι a j κ ε f J K.cover := by
  have hd := hG.dimension_of_isolated_curve hx N ι hu.2 hy hi
  obtain ⟨f,j,hj,h⟩ := hG.curve_fine_packets hx N ι hy hu hm hg (.inl hd)
  refine ⟨f,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,η,δ,he,hh,hd,h⟩ := h κ hk
  refine ⟨ε,η,δ,he,hh,hd,?_⟩
  filter_upwards [h,hu.2.eventually (eventually_ge_atTop 1)] with a h hu
  refine ⟨h.1,fun r V l hl => ?_⟩
  exact h.2 _ _ (matrices_continuous _ _) ((Nat.cast_le.mpr (matrices_degree _ _)).trans (level_size r l _ hu hl))

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
