import ZilberPink.LevelReturnCurve
import ZilberPink.LevelReturnFine

/-!
# Uniform saving for the finite monodromy levels of an arithmetic curve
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
open DiskMoments.FieldCover
variable {g : ℝ}

include hG hx in
theorem curve_fine_packets (hy : ∀ᶠ a in (I : Filter ℕ), y a ∘ ι ∈ G.planeModel.F.affine)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u g (fun a => y a i)) (hg : Gap I u g y)
    (ha : dimension N.s ≤ 1 ∨ Adelic.RationalSpecialization) :
    ∃ (f : JetRing m) (j : Fin (dimension N.s) ↪ Fin m), IndependentResidue I u g (fun a => y a ∘ j) ∧
      ∀ κ > g, ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
        Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
        ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
          (ρ : M.LoopCompletion x →* H), Continuous ρ → (Nat.card ρ.range:ℝ) ≤ fineScale u η a →
          ∃ (K : hG.KernelAt hx ρ) (J : CoeffField) (_ : NumberField J),
            Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J:ℝ) ≤ fineScale u δ a ∧
            N.LevelPackets ι a j κ ε f J K.cover := by
  obtain ⟨C,t,hK⟩ := hG.exists_level_kernel hx
  obtain ⟨K,_⟩ := hK Unit 1 continuous_const
  obtain ⟨f,j,_,hj,h⟩ := N.fine_level_packets ι K.arithmetic_base hy hu hm hg ha
  refine ⟨f,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,γ,he,hγ,h⟩ := h κ hk
  let η := γ/((t:ℝ)+1)
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηγ : η*((t:ℝ)+1) = γ := div_mul_cancel₀ _ (by positivity)
  have ht : η ≤ γ := by nlinarith only [hηγ,hη,Nat.cast_nonneg (α:=ℝ) t]
  refine ⟨ε,η,γ+γ,he,hη,add_pos hγ hγ,?_⟩
  filter_upwards [h,hu.2.eventually (eventually_ge_atTop 1),
    (tendsto_fineScale hu.2 hη).eventually (eventually_ge_atTop (C:ℝ))] with a h hu hC
  obtain ⟨hF,B,hB,hg,_,hd,h⟩ := h
  letI := hB
  refine ⟨hF,?_⟩
  intro H _ _ _ _ ρ hc hb
  obtain ⟨K,hdeg⟩ := hK H ρ hc
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr hu
  have hK : (finrank ℚ K.field:ℝ) ≤ fineScale u γ a := by
    calc
      _ ≤ (C:ℝ) * (Nat.card ρ.range:ℝ)^t := by exact_mod_cast hdeg
      _ ≤ fineScale u η a * (fineScale u η a)^t := by
        have : 0 ≤ fineScale u η a := (Nat.cast_nonneg _).trans hC
        gcongr
      _ = _ := by
        unfold fineScale
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),← Real.rpow_add (zero_lt_one.trans_le hu'),
          show η+η*(t:ℝ) = γ by linarith]
  haveI : NumberField ↥(B ⊔ K.field) := NumberField.of_module_finite ℚ _
  refine ⟨K,B ⊔ K.field,inferInstance,hg.trans le_sup_left,le_sup_right,?_,
    h _ hK _ _ _ K.cover rfl K.arithmetic_cover (hb.trans (Real.rpow_le_rpow_of_exponent_le hu' ht))⟩
  calc
    _ ≤ (finrank ℚ B:ℝ) * (finrank ℚ K.field:ℝ) := by exact_mod_cast IntermediateField.finrank_sup_le B K.field
    _ ≤ fineScale u γ a * fineScale u γ a := mul_le_mul hd hK (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd)
    _ = _ := (Real.rpow_add (zero_lt_one.trans_le hu') _ _).symm

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
