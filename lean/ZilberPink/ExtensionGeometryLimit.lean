import ZilberPink.ExtensionGeometryMass

/-!
# The polarized limit of a generically horizontal marking

Convergence is in the generic neighborhood filter. Isolated
bad values of the given function do not affect this result.
-/

namespace ZilberPink.Coordinates.HorizontalExtension

open PuncturedLine Set Filter Metric ComplexGerms FixedPart FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec d → Mat r} {x : Vec d}

private theorem mass_bound (h : ∀ᶠ y in generic x, MarkedAt w a Q H y) (v : Vec r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in generic x, ∀ p, mass w a Q (H y) v p ≤ C := by
  obtain ⟨B,hB,hm⟩ := exists_mass_upper h
  let C := 1 + ∑ i, mass w a Q B v (a i)
  have hC : 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg (fun i _ => mass_nonneg hB v (a i)))
  have ht (i) : mass w a Q B v (a i) < C :=
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => mass_nonneg hB v (a j)) (Finset.mem_univ i))
      (lt_add_of_pos_left _ zero_lt_one)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_all.mpr (fun i => hm v _ C (ht i))] with y hy p
  by_cases hn : mass w a Q (H y) v p = 0
  · rwa [hn]
  obtain ⟨i,rfl⟩ := label_of_mass hn
  exact hy i

private theorem parts_bound (h : ∀ᶠ y in generic x, MarkedAt w a Q H y) :
    ∃ C : ℝ, ∀ᶠ y in generic x, ∀ p, ‖parts a (H y) p‖ ≤ C := by
  classical
  have hh (i j : Fin r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in generic x, ∀ p, ‖parts a (H y) p i j‖ ≤ C := by
    let v : Vec r := Pi.single j 1
    obtain ⟨L,hL,hl⟩ := mass_bound h (dualVector Q i)
    obtain ⟨M,hM,hm⟩ := mass_bound h v
    refine ⟨L*M+1,by positivity,?_⟩
    filter_upwards [h,hl,hm] with z hz hl hm p
    have he := (entry_sq_le_mass hz.1 v p i).trans (mul_le_mul (hl p) (hm p) (mass_nonneg hz.1 v p) hL)
    have hp : hodgeComponent a (H z) v p i = parts a (H z) p i j := by
      rw [← parts_apply]
      simp [v]
    rw [hp] at he
    nlinarith only [he,sq_nonneg (‖parts a (H z) p i j‖-1/2)]
  choose C hC hh using hh
  let A := ∑ i, ∑ j, C i j
  have ha : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  refine ⟨A,?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with z hz p
  refine (pi_norm_le_iff_of_nonneg ha).mpr fun i => (pi_norm_le_iff_of_nonneg ha).mpr fun j => (hz i j p).trans ?_
  exact (Finset.single_le_sum (fun k _ => hC i k) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hC k l) (Finset.mem_univ i))

theorem exists_limit (h : ∀ᶠ y in generic x, MarkedAt w a Q H y) :
    ∃ B : Mat r, Polarized w a Q B ∧ Tendsto (fun y => parts a (H y)) (generic x) (𝓝 (parts a B)) := by
  obtain ⟨B,hB,hm⟩ := exists_mass_upper h
  obtain ⟨C,hC⟩ := parts_bound h
  let K := {T : ℤ → Mat r | ∀ p, T p ∈ closedBall 0 C}
  have hk : IsCompact K := isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  have hf : ∀ᶠ z in generic x, parts a (H z) ∈ K := hC.mono fun z hz p => by simpa using hz p
  refine ⟨B,hB,hk.tendsto_nhds_of_unique_mapClusterPt hf ?_⟩
  intro T _ hT
  have hS := Splits.of_cluster (h.mono fun _ hz => splits_parts hz.1) hT
  apply hS.eq_of_le (splits_parts hB)
  intro p v
  rw [componentMass_parts]
  refine le_of_forall_gt_imp_ge_of_dense fun m hlt => ?_
  exact (isClosed_le (continuous_componentMass w Q p v) continuous_const).mem_of_mapClusterPt hT
    ((hm v p m hlt).mono fun y hy => by simpa only [mem_setOf_eq,componentMass_parts] using hy)

end ZilberPink.Coordinates.HorizontalExtension
