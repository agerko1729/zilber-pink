import ZilberPink.SeparatedSlice
import ZilberPink.FlagStabilizer

/-!
# Finitely many local changes of flag coordinates

Two nearby slice parameters representing the same point of
the quotient differ by one of the germ maps of the finite
central flag stabilizer.
-/

namespace ZilberPink.Coordinates.PolarizedQuotient

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} (C : polarizedFrames w a Q)

theorem tendsto_lowerFrame_one : Tendsto (lowerFrame C) (𝓝 1) (𝓝 C) := by
  rw [nhds_subtype, tendsto_comap_iff]
  have ht : Tendsto (fun R : Mat r => C.val * R) (𝓝 1) (𝓝 C.val) := by
    simpa using (continuous_const.mul continuous_id : Continuous (fun R : Mat r => C.val * R)).tendsto 1
  intro U hU
  change ∀ᶠ R in 𝓝 1, (lowerFrame C R).val ∈ U
  filter_upwards [ht.eventually hU] with R h
  unfold lowerFrame
  split
  · exact h
  · exact mem_of_mem_nhds hU

theorem exists_local_symmetries
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (A : Set (PolarizedQuotient w a Q Γ)) :
    ∃ (ι : Type) (_ : Finite ι) (b : ι → Mat r → Mat r),
      (∀ i, AnalyticAt ℂ (b i) 1 ∧ b i 1 = 1 ∧ ∀ᶠ R in 𝓝 1,
        R ∈ slicePreimage Γ C univ A → b i R ∈ slicePreimage Γ C univ A) ∧
      ∀ᶠ t in 𝓝 ((1 : Mat r), (1 : Mat r)), t.1 ∈ slicePreimage Γ C univ A →
        t.2 ∈ slicePreimage Γ C univ A → mk Γ (lowerFrame C t.1) = mk Γ (lowerFrame C t.2) →
        ∃ i, b i t.1 = t.2 := by
  letI := finite_flagStabilizer hQ hI C
  choose b hb h₀ hm using fun e : flagStabilizer Γ C => exists_stabilizer_germ hQ e A
  refine ⟨flagStabilizer Γ C, inferInstance, b, fun i =>
    ⟨hb i, h₀ i, (hm i).mono fun _ h hv => (h hv).1⟩, ?_⟩
  let p : Mat r × Mat r := (1, 1)
  have h₁ := (tendsto_lowerFrame_one C).comp (continuous_fst.tendsto p)
  have h₂ := (tendsto_lowerFrame_one C).comp (continuous_snd.tendsto p)
  filter_upwards [(h₁.prodMk_nhds h₂).eventually (eventually_mk_eq_iff_stabilizer hQ hI C),
    (continuous_fst.tendsto p).eventually (eventually_all.mpr hm)] with t he hv hS hT h
  obtain ⟨i, hi⟩ := he.mp h
  obtain ⟨hu, hh⟩ := hv i hS
  obtain ⟨_, _, hd, hl⟩ := lowerFrame_spec hu
  obtain ⟨hT', _, hd', hl'⟩ := lowerFrame_spec hT
  refine ⟨i, LowerGauge.eq_of_lower_step_eq C.property.1 hd hd' hl hl' fun j => ?_⟩
  have hj := hi j
  change step a (lowerFrame C t.2).val j = i.val.l.mulVec '' step a (lowerFrame C t.1).val j at hj
  rw [hT', (lowerFrame_spec hS).1] at hj
  exact (hh j).trans hj.symm

end ZilberPink.Coordinates.PolarizedQuotient