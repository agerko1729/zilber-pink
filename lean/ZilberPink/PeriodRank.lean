import ZilberPink.DomainBound
import ZilberPink.PeriodFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rank of the period derivative on holomorphic plots

In an adapted frame the differential of the flag is represented by
the strictly filtration-lowering entries of the frame derivative.
Restricting the parameter space to a complement of the kernel turns
any plot into an injectivity test of dimension equal to this rank.
-/

namespace ZilberPink.Coordinates

open Filter Module
open scoped Topology

variable {r d k : ℕ}

/-- The directional derivative of the frame as a complex linear map. -/
noncomputable def tangentMap (B : Vec d → Mat r) : Vec d →ₗ[ℂ] Mat r where
  toFun := tangent B
  map_add' u v := by ext i j; exact map_add _ u v
  map_smul' c v := by ext i j; exact map_smul _ c v

/-- Components of the derivative of the columns modulo their own
filtration steps, in the frame at the origin. -/
noncomputable def flagDerivative (a : Fin r → ℤ) (B : Vec d → Mat r) :
    Vec d →ₗ[ℂ] (lowerEntries a → ℂ) where
  toFun v ij := ((B 0)⁻¹ * tangentMap B v) ij.val.1 ij.val.2
  map_add' u v := by funext ij; simp [mul_add]
  map_smul' c v := by funext ij; simp

/-- Complex rank of the flag derivative at the origin. -/
noncomputable def flagRank (a : Fin r → ℤ) (B : Vec d → Mat r) : ℕ :=
  finrank ℂ (flagDerivative a B).range

variable {a b : Fin r → ℤ} {A B H : Vec d → Mat r}

theorem flagDerivative_eq_zero_iff (hB : (B 0).det ≠ 0) (v : Vec d) :
    flagDerivative a B v = 0 ↔ v ∈ flagKernel a B := by
  have hu := isUnit_iff_ne_zero.mpr hB
  constructor
  · intro h j
    apply (mem_step_iff a (B 0) hu _ _).2
    intro i hi
    have hij : (i, j) ∈ lowerEntries a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hi⟩
    exact congrFun h ⟨(i, j), hij⟩
  · intro h
    funext ij
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    exact (mem_step_iff a (B 0) hu _ _).1 (h j) i
      (not_le_of_gt (Finset.mem_filter.mp hij).2)

theorem flagRank_le_lowerEntries (a : Fin r → ℤ) (B : Vec d → Mat r) :
    flagRank a B ≤ (lowerEntries a).card := by
  simpa only [flagRank, Module.finrank_pi, Fintype.card_coe] using
    (flagDerivative a B).range.finrank_le

theorem flagRank_eq_of_flagKernel_eq (hA : (A 0).det ≠ 0) (hB : (B 0).det ≠ 0)
    (he : flagKernel a A = flagKernel b B) : flagRank a A = flagRank b B := by
  have hk : (flagDerivative a A).ker = (flagDerivative b B).ker := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_ker, flagDerivative_eq_zero_iff hA,
      flagDerivative_eq_zero_iff hB, he]
  have ha := (flagDerivative a A).finrank_range_add_finrank_ker
  rw [hk] at ha
  exact Nat.add_right_cancel (ha.trans (flagDerivative b B).finrank_range_add_finrank_ker.symm)

theorem flagRank_eq_dim (hB : (B 0).det ≠ 0) (hk : flagKernel a B ⊆ {0}) :
    flagRank a B = d := by
  have hi : Function.Injective (flagDerivative a B) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v hv =>
      hk ((flagDerivative_eq_zero_iff hB v).1 hv))
  simpa only [flagRank, Vec, Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_range_of_inj hi

theorem flagRank_eq_zero_iff (hB : (B 0).det ≠ 0) :
    flagRank a B = 0 ↔ flagKernel a B = Set.univ := by
  rw [flagRank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro v
    apply (flagDerivative_eq_zero_iff hB v).1
    rw [h, LinearMap.zero_apply]
  · intro h
    apply LinearMap.ext
    intro v
    exact (flagDerivative_eq_zero_iff hB v).2 (h.symm ▸ Set.mem_univ v)

variable (L : Vec k →L[ℂ] Vec d)

private theorem tendsto_origin : Tendsto L (𝓝 (0 : Vec k)) (𝓝 (0 : Vec d)) := by
  simpa only [map_zero] using L.continuous.tendsto 0

theorem tangent_comp_linear (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (v : Vec k) :
    tangent (B ∘ L) v = tangent B (L v) := by
  ext i j
  have hd : DifferentiableAt ℂ (fun t => B t i j) (L 0) := by
    rw [map_zero]
    exact (hb i j).differentiableAt
  change fderiv ℂ ((fun t => B t i j) ∘ L) 0 v = _
  rw [fderiv_comp 0 hd L.differentiableAt, L.fderiv, map_zero]
  rfl

theorem mem_flagKernel_comp_linear (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (v : Vec k) :
    v ∈ flagKernel a (B ∘ L) ↔ L v ∈ flagKernel a B := by
  simp only [flagKernel, Set.mem_setOf_eq, tangent_comp_linear L hb, Function.comp_apply, map_zero]

theorem HorizontalFrame.comp_linear (hb : HorizontalFrame a H B) :
    HorizontalFrame a (H ∘ L) (B ∘ L) where
  analytic i j := (hb.analytic i j).comp_of_eq (L.analyticAt 0) L.map_zero
  flags := (tendsto_origin L).eventually hb.flags
  horizontal v j := by
    rw [tangent_comp_linear L hb.analytic, Function.comp_apply, map_zero]
    exact hb.horizontal (L v) j

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {f : Vec d → X}

theorem ProjectiveModel.Plot.comp_linear (hf : M.Plot f) : M.Plot (f ∘ L) := by
  obtain ⟨j, hj, ha⟩ := hf
  exact ⟨j, (tendsto_origin L).eventually hj, ha.comp_of_eq (L.analyticAt 0) L.map_zero⟩

/-- Lift coordinates on the image through a linear section. Its image
in the parameter space is a complement of the kernel. -/
private theorem exists_rank_restriction (D : Vec d →ₗ[ℂ] (lowerEntries a → ℂ)) :
    ∃ L : Vec (finrank ℂ D.range) →L[ℂ] Vec d, ∀ v, D (L v) = 0 → v = 0 := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let e := (finBasis ℂ D.range).equivFun.symm
  refine ⟨LinearMap.toContinuousLinearMap (s.comp e.toLinearMap), ?_⟩
  intro v hv
  have hz : (D.rangeRestrict.comp s) (e v) = 0 := Subtype.ext hv
  rw [hs, LinearMap.id_apply] at hz
  exact e.map_eq_zero_iff.mp hz

namespace Variation

variable (V : Variation M r) {i : X}

theorem periodTest_zero {Z : Set X} (hne : Z.Nonempty) : V.periodTest Z 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨j, hj, _⟩ := V.openPatch x x (V.covers x)
  apply (V.periodTest_iff_all_frames Z 0).2
  refine ⟨fun _ => x, ⟨j, Eventually.of_forall fun _ => hj, analyticAt_const⟩,
    Eventually.of_forall fun _ => hx, ?_⟩
  intro _ _ _ _ v _
  exact Subsingleton.elim v 0

/-- Restriction of the plot and its horizontal frame realizes the full
rank of the flag derivative as an injectivity test. -/
theorem periodTest_flagRank {Z : Set X} (hf : M.Plot f) (hz : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ Z)
    (hi : f 0 ∈ V.patch i) (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    V.periodTest Z (flagRank V.label B) := by
  obtain ⟨L, hL⟩ := exists_rank_restriction (flagDerivative V.label B)
  have hpatch := hf.eventually_of_near (V.openPatch i _ hi)
  refine ⟨i, f ∘ L, B ∘ L, hf.comp_linear L, (tendsto_origin L).eventually (hpatch.and hz),
    hb.comp_linear L, ?_⟩
  intro v hv
  apply hL v
  apply (flagDerivative_eq_zero_iff hb.flags.self_of_nhds.1 (L v)).2
  exact (mem_flagKernel_comp_linear L hb.analytic v).1 hv

variable [IrreducibleSpace X] {Z : Subvariety X}

theorem flagRank_le_period (hf : M.Plot f) (hz : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Z : Set X))
    (hi : f 0 ∈ V.patch i) (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    (flagRank V.label B : ℤ) ≤ V.data.p Z := by
  classical
  have hcard : (lowerEntries V.label).card ≤ r * r := by
    simpa using Finset.card_le_univ (lowerEntries V.label)
  apply Int.ofNat_le.mpr
  exact Nat.le_findGreatest ((flagRank_le_lowerEntries V.label B).trans hcard)
    (V.periodTest_flagRank hf hz hi hb)

theorem flagKernel_eq_univ_of_period_zero (hp : V.data.p Z = 0) (hf : M.Plot f)
    (hz : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Z : Set X))
    (hi : f 0 ∈ V.patch i) (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
    flagKernel V.label B = Set.univ := by
  have h := V.flagRank_le_period hf hz hi hb
  apply (flagRank_eq_zero_iff hb.flags.self_of_nhds.1).1
  omega

/-- The same bound holds in any holomorphic adapted frame, without
having to check transversality again in that frame. -/
theorem adapted_flagRank_le_period (hf : M.Plot f)
    (hz : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Z : Set X)) (hi : f 0 ∈ V.patch i)
    (hb : ∀ u j, AnalyticAt ℂ (fun t => B t u j) 0)
    (he : ∀ᶠ t in 𝓝 (0 : Vec d), (B t).det ≠ 0 ∧
      ∀ p, step b (B t) p = step V.label (V.H i (f t)) p) :
    (flagRank b B : ℤ) ≤ V.data.p Z := by
  obtain ⟨A, ha⟩ := V.transversality i d f hf (hf.eventually_of_near (V.openPatch i _ hi))
  have hk : flagKernel b B = flagKernel V.label A :=
    flagKernel_eq hb he.self_of_nhds.1 ha.analytic ha.flags.self_of_nhds.1
      ((he.and ha.flags).mono fun _ ht p => (ht.1.2 p).trans (ht.2.2 p).symm)
  rw [flagRank_eq_of_flagKernel_eq he.self_of_nhds.1 ha.flags.self_of_nhds.1 hk]
  exact V.flagRank_le_period hf hz hi ha

theorem adapted_flagKernel_eq_univ_of_period_zero (hp : V.data.p Z = 0) (hf : M.Plot f)
    (hz : ∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Z : Set X)) (hi : f 0 ∈ V.patch i)
    (hb : ∀ u j, AnalyticAt ℂ (fun t => B t u j) 0)
    (he : ∀ᶠ t in 𝓝 (0 : Vec d), (B t).det ≠ 0 ∧
      ∀ p, step b (B t) p = step V.label (V.H i (f t)) p) :
    flagKernel b B = Set.univ := by
  have h := V.adapted_flagRank_le_period hf hz hi hb he
  apply (flagRank_eq_zero_iff he.self_of_nhds.1).1
  omega

/-- The coordinate period dimension is attained and is the largest
rank over all plots, markings and adapted holomorphic frames. -/
theorem period_isGreatest (Z : Subvariety X) :
    IsGreatest {q : ℤ | ∃ (d : ℕ) (i : X) (f : Vec d → X) (b : Fin r → ℤ) (B : Vec d → Mat r),
      M.Plot f ∧ (∀ᶠ t in 𝓝 (0 : Vec d), f t ∈ (Z : Set X)) ∧ f 0 ∈ V.patch i ∧
      (∀ u j, AnalyticAt ℂ (fun t => B t u j) 0) ∧
      (∀ᶠ t in 𝓝 (0 : Vec d), (B t).det ≠ 0 ∧
        ∀ p, step b (B t) p = step V.label (V.H i (f t)) p) ∧
      (flagRank b B : ℤ) = q} (V.data.p Z) := by
  classical
  constructor
  · obtain ⟨i, f, B, hf, hz, hb, hk⟩ :=
      Nat.findGreatest_spec (Nat.zero_le (r * r)) (V.periodTest_zero Z.isIrreducible.1)
    refine ⟨_, i, f, V.label, B, hf, hz.mono fun _ ht => ht.2, hz.self_of_nhds.1,
      hb.analytic, hb.flags, ?_⟩
    exact congrArg (fun n : ℕ => (n : ℤ)) (flagRank_eq_dim hb.flags.self_of_nhds.1 hk)
  · rintro _ ⟨d, i, f, b, B, hf, hz, hi, hb, he, rfl⟩
    exact V.adapted_flagRank_le_period hf hz hi hb he

end Variation
end ZilberPink.Coordinates
