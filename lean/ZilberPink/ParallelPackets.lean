import ZilberPink.ParallelBudget
import ZilberPink.ParallelMark
import ZilberPink.ParallelPlate

/-!
# Simultaneous returns for all monodromy actions on moving slices
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} {D : F.ParallelField A}
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}
open DiskMoments DiskMoments.FieldCover SheetReturns
variable [IrreducibleSpace X] {hM : M.StableOverAlgebraics} (hF : F.Arithmetic hM)
    {y : ℕ → Vec (n+1)}
local instance (w : A.offsets) : IrreducibleSpace (F.slice (A.line w)) := F.irreducible_slice _

def Packets (B : D.Mark) (N : MaximalSystem I u y) (a : ℕ) (j : Fin (dimension N.s) ↪ Fin (n+1))
    (κ ε η δ : ℝ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
    (ρ : B.N.LoopCompletion B.x →* H), Continuous ρ → (Nat.card ρ.range:ℝ) ≤ fineScale u η a →
    ∃ (K : (B.arithmetic hF).KernelAt B.point_arithmetic ρ) (J : CoeffField) (_ : NumberField J),
      Gaussian.field ≤ J ∧ B.J ≤ K.field ∧ K.field ≤ J ∧ (finrank ℚ J:ℝ) ≤ fineScale u δ a ∧
      ∀ T : N.FineSheet a j (fineRadius u κ a),
        let U := ball (y a ∘ j) (fineRadius u κ a)
        ∃ hv : MapsTo T.lift U K.cover.base,
          ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i : T.labels K.cover hv,
            K.AllTranslations T hv i J (U ∩ principal p) (fineScale u ε a) ((fineScale u κ a)^(1-ε))

private theorem degree_le {a t C m : ℕ} {η δ : ℝ} (hu : 1 ≤ u a) (ht : η*((t:ℝ)+1) ≤ δ)
    (hC : (C:ℝ) ≤ fineScale u η a) (hm : (m:ℝ) ≤ fineScale u η a) :
    ((C*m^t:ℕ):ℝ) ≤ fineScale u δ a := by
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr hu
  calc
    _ ≤ fineScale u η a * (fineScale u η a)^t := by
      rw [Nat.cast_mul,Nat.cast_pow]
      exact mul_le_mul hC (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) (by positivity) ((Nat.cast_nonneg _).trans hC)
    _ = fineScale u (η*((t:ℝ)+1)) a := by
      unfold fineScale
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),← Real.rpow_add (zero_lt_one.trans_le hu')]
      congr 1
      ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hu' ht

theorem moving_packets (B : ℕ → D.Mark) (N : MaximalSystem I u y) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hdeg : Subpower I (fun a => finrank ℚ (B a).J) u) (ht : Small I u (fun a => (B a).a.val))
    (hd : dimension N.s = 1) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ F.plate A (B a).a)
    (hm : ∀ i, Moderate I u 0 (fun a => y a i)) (hg : Gap I u 0 y) :
    ∃ j : Fin (dimension N.s) ↪ Fin (n+1), IndependentResidue I u 0 (fun a => y a ∘ j) ∧
      ∀ κ > (0:ℝ), ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
        Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧ Packets hF (B a) N a j κ ε η δ := by
  obtain ⟨t,hK⟩ := D.level_bound
  obtain ⟨j,hj,h⟩ := N.exists_componentBudget ⟨le_rfl,hu⟩ hm hg
  obtain ⟨c,hc,hc'⟩ := N.exists_regular_field hu
  have hp := D.prime_plate N hu ht hy
  have hlow := lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e))
  have hne := hy.mono fun _ h => ((D.equations _).mp h.1).1
  refine ⟨j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,δ,he,hδ,h⟩ := h κ hk
  let η := min (δ/((t:ℝ)+1)) (κ*(ε/2))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηγ : η*((t:ℝ)+1) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have hbits := (subpower_iff_rpow hu).mp (hc.mul (hdeg.mul (subpower_const hu A.f.natDegree.factorial))) η hη
  have hmap := N.fine_subset_regularOpen (j:=j) ⟨le_rfl,hu⟩ hm hg hk hlow hne
  refine ⟨ε/2,η,δ,half_pos he,hη,hδ,?_⟩
  filter_upwards [h,hc',hp,hmap,hbits,hu.eventually (eventually_ge_atTop 1)] with a h hc hp hm hb hu
  obtain ⟨E,hE,hg,hc,hreg⟩ := hc
  letI := hE
  refine ⟨h.1,?_⟩
  intro H _ _ _ _ ρ hs hρ
  let b := B a
  obtain ⟨K,hK',hd'⟩ := hK b.a (b.arithmetic hF) b.x b.point_arithmetic b.J b.includeField b.values H ρ hs
  let J := E ⊔ K.field
  letI : NumberField J := NumberField.of_module_finite ℚ _
  have hf : D.E ≤ J := b.includeField.trans (hK'.trans le_sup_right)
  have hcost : (finrank ℚ J:ℝ) ≤ fineScale u δ a := by
    apply le_trans _ (degree_le hu hηγ hb hρ)
    apply Nat.cast_le.mpr
    exact (IntermediateField.finrank_sup_le E K.field).trans ((Nat.mul_le_mul hc hd').trans_eq (mul_assoc ..).symm)
  let V := (N.chart a).regularOpen F.pole
  obtain ⟨hv,ho,hr⟩ := hreg J le_sup_left F.pole (fun e => hf (D.pole e))
  have hbase : V ⊆ K.cover.base := by
    intro v hv
    apply (F.affine_slice A b.a v).mpr
    have hn := hv.2
    rw [map_mul,mul_ne_zero_iff] at hn
    exact hp _ hv.1 hn.2
  refine ⟨K,J,inferInstance,hg.trans le_sup_left,hK',le_sup_right,hcost,fun T => ?_⟩
  exact K.translations_of_budget hd hu he (min_le_right ..) h le_sup_right (hg.trans le_sup_left) hcost hρ
    hbase (fun _ hx => hx.1) hv ho (fun z hz => ⟨_,hr z hz⟩) T (hm h.1 _ le_rfl T)

end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
