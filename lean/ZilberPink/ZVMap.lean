import ZilberPink.YFWhole
import ZilberPink.ZVDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Comparison of Dirichlet infima under a marked change of variable

The coefficient multiplying the absolute Jacobian is
the bound for planar dilatation. Only the open base
is used in the change of variables.
-/

namespace ZilberPink.Energy.Cut

open Set Filter Hermitian MeasureTheory Function
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

noncomputable section

variable {F Ω Θ : Type*} [Group F] [TopologicalSpace Ω] [TopologicalSpace Θ]
  {r : ℕ} {X : FlatCover F Ω} {Y : FlatCover F Θ} {ρ : F →* Mat r}

def wholeEnergy (X : FlatCover F Ω) (ρ : F →* Mat r) : ℝ := sInf (wholeValues X ρ)

theorem wholeValues_nonneg {x : ℝ} (hx : x ∈ wholeValues X ρ) : 0 ≤ x := by
  obtain ⟨M,_,rfl⟩ := hx
  exact div_nonneg (integral_nonneg M.baseDensity_nonneg) (by norm_num)

theorem wholeEnergy_nonneg (h : (wholeValues X ρ).Nonempty) : 0 ≤ wholeEnergy X ρ :=
  le_csInf h fun _ hx => wholeValues_nonneg hx

theorem wholeEnergy_le {x : ℝ} (hx : x ∈ wholeValues X ρ) : wholeEnergy X ρ ≤ x :=
  csInf_le ⟨0,fun _ hy => wholeValues_nonneg hy⟩ hx

structure MarkedMap (X : FlatCover F Ω) (Y : FlatCover F Θ) where
  base : ℂ → ℂ
  bij : BijOn base X.base Y.base
  smooth : ∀ z ∈ X.base, ContDiffAt ℝ 1 base z
  lift : Ω → Θ
  continuous : Continuous lift
  proj : ∀ p, Y.z (lift p) = base (X.z p)
  equivariant : ∀ a p, lift (X.deck a p) = Y.deck a (lift p)

namespace MarkedMap

variable (φ : MarkedMap X Y)

def Bounded (K : ℝ) : Prop :=
  ∀ z ∈ X.base, ‖fderiv ℝ φ.base z‖^2 ≤ K * |(fderiv ℝ φ.base z).det|

def pull (M : FlatMetric Y ρ) : FlatMetric X ρ where
  value := M.value ∘ φ.lift
  pos := fun _ => M.pos _
  localForm := fun p => M.localForm (φ.lift p) ∘ φ.base
  smooth := fun p => by
    have ha := M.smooth (φ.lift p)
    rw [φ.proj] at ha
    exact ha.comp _ (φ.smooth _ (X.proj p).property)
  agrees := fun p => by
    filter_upwards [φ.continuous.continuousAt.eventually (M.agrees (φ.lift p))] with q hq
    change M.value (φ.lift q) = M.localForm (φ.lift p) (φ.base (X.z q))
    rw [← φ.proj]
    exact hq
  equivariant := fun a p => by
    change M.value (φ.lift (X.deck a p)) = _
    rw [φ.equivariant,M.equivariant]
    rfl

theorem density_le (M : FlatMetric Y ρ) {z : ℂ} (hz : z ∈ X.base) :
    (φ.pull M).baseDensity z ≤ ‖fderiv ℝ φ.base z‖^2 * M.baseDensity (φ.base z) := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have he : X.z p = z := congrArg Subtype.val hp
  have hq : Y.z (φ.lift p) = φ.base z := (φ.proj p).trans (congrArg φ.base he)
  have hh := M.smooth (φ.lift p)
  have hpos := M.local_pos (φ.lift p)
  rw [hq] at hh hpos
  have h₁ := (φ.pull M).baseDensity_eq p
  have h₂ := M.baseDensity_eq (φ.lift p)
  rw [he] at h₁
  rw [hq] at h₂
  rw [h₁,h₂]
  exact density_comp ((φ.smooth z hz).differentiableAt one_ne_zero) (hh.differentiableAt one_ne_zero) hpos

theorem compare {K : ℝ} (h : φ.Bounded K) (M : FlatMetric Y ρ) (hi : IntegrableOn M.baseDensity Y.base) :
    IntegrableOn (φ.pull M).baseDensity X.base ∧ (φ.pull M).total X.base ≤ K * M.total Y.base := by
  let d := fun z => |(fderiv ℝ φ.base z).det| * M.baseDensity (φ.base z)
  have hs := X.open_base.measurableSet
  have hf : ∀ x ∈ X.base, HasFDerivWithinAt φ.base (fderiv ℝ φ.base x) X.base x :=
    fun x hx => ((φ.smooth x hx).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hdi : IntegrableOn d X.base :=
    (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf φ.bij.injOn M.baseDensity).mp
      (by rwa [φ.bij.image_eq])
  have he : M.total Y.base = ∫ z in X.base, d z := by
    unfold FlatMetric.total
    rw [← φ.bij.image_eq]
    exact integral_image_eq_integral_abs_det_fderiv_smul volume hs hf φ.bij.injOn M.baseDensity
  have hle (z : ℂ) (hz : z ∈ X.base) : (φ.pull M).baseDensity z ≤ K * d z :=
    (φ.density_le M hz).trans ((mul_le_mul_of_nonneg_right (h z hz) (M.baseDensity_nonneg _)).trans_eq (mul_assoc ..))
  have hh : IntegrableOn (φ.pull M).baseDensity X.base := by
    refine (hdi.const_mul K).mono' ((φ.pull M).continuousOn_density.aestronglyMeasurable hs) ?_
    filter_upwards [ae_restrict_mem hs] with z hz
    rw [Real.norm_of_nonneg ((φ.pull M).baseDensity_nonneg z)]
    exact hle z hz
  refine ⟨hh,?_⟩
  rw [he,← integral_const_mul]
  exact setIntegral_mono_on hh (hdi.const_mul K) hs hle

theorem values_le {K : ℝ} (h : φ.Bounded K) {e : ℝ} (he : e ∈ wholeValues Y ρ) :
    ∃ s ∈ wholeValues X ρ, s ≤ K*e := by
  obtain ⟨M,hi,rfl⟩ := he
  obtain ⟨hi',hl⟩ := φ.compare h M hi
  refine ⟨_,⟨φ.pull M,hi',rfl⟩,?_⟩
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hl (by norm_num)

theorem nonempty {K : ℝ} (h : φ.Bounded K) (hne : (wholeValues Y ρ).Nonempty) :
    (wholeValues X ρ).Nonempty := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨s,hs,_⟩ := φ.values_le h he
  exact ⟨s,hs⟩

theorem whole_le {K : ℝ} (hK : 0 < K) (h : φ.Bounded K) (hne : (wholeValues Y ρ).Nonempty) :
    wholeEnergy X ρ ≤ K * wholeEnergy Y ρ := by
  rw [mul_comm,← div_le_iff₀ hK]
  refine le_csInf hne fun e he => ?_
  obtain ⟨s,hs,hl⟩ := φ.values_le h he
  exact (div_le_iff₀ hK).mpr ((wholeEnergy_le hs).trans (hl.trans_eq (mul_comm ..)))

end MarkedMap
end
end ZilberPink.Energy.Cut
