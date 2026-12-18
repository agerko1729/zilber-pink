import ZilberPink.GapDirections
import ZilberPink.Generic
import ZilberPink.PeriodDimension

/-!
# Generic differential rank on a connected analytic piece

An attained lower bound on the rank of a holomorphic matrix holds on a
dense open set of the parameter domain. For a flag plot, the
generic affine chart rank bounds the flag rank at the center,
including when the base plot ramifies there.
-/

namespace ZilberPink.Coordinates

open Filter Module Set
open scoped Topology

variable {d n r k : ℕ} {I J : Type} [Fintype I] [Fintype J]
  {A : Vec d → Matrix I J ℂ} {U : Set (Vec d)}

/-- A single full rank minor at one point gives a dense open
neighborhood of that point with at least the same rank. -/
private theorem dense_rank_minor (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) U) (u : U) :
    ∃ S : Set U, u ∈ S ∧ IsOpen S ∧ Dense S ∧ ∀ v ∈ S, (A u).rank ≤ (A v).rank := by
  obtain ⟨i, j, h⟩ := MinorCorrection.exists_fullRank_minor (A u)
  let p := fun t => ((A t).submatrix i j).det
  have hp : AnalyticOnNhd ℝ p U := by
    intro t ht
    have ha' : AnalyticAt ℂ p t := by
      unfold p
      simp_rw [Matrix.det_apply']
      apply Finset.analyticAt_fun_sum
      intro σ _
      apply AnalyticAt.mul analyticAt_const
      exact Finset.analyticAt_fun_prod _ fun l _ => ha (i (σ l)) (j l) t ht
    exact ha'.restrictScalars
  obtain ⟨h₁, h₂⟩ := dense_analytic_nonzero ho hc hp ⟨u, u.property, h⟩
  refine ⟨_, h, h₁, h₂, fun v hv => ?_⟩
  have he : ((A v).submatrix i j).rank = (A u).rank := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero hv).rank_matrix
  exact he.ge.trans ((A v).rank_submatrix_le i j)

theorem isOpen_dense_analytic_rank (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun t => A t i j) U) (hk : ∃ t ∈ U, k ≤ (A t).rank) :
    IsOpen {t : U | k ≤ (A t).rank} ∧ Dense {t : U | k ≤ (A t).rank} := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨S, hs, hs', _, hl⟩ := dense_rank_minor ho hc ha u
    exact mem_of_superset (hs'.mem_nhds hs) fun v hv => hu.trans (hl v hv)
  · obtain ⟨u, hu, hku⟩ := hk
    obtain ⟨S, _, _, hs, hl⟩ := dense_rank_minor ho hc ha ⟨u, hu⟩
    exact hs.mono fun v hv => hku.trans (hl v hv)

omit [Fintype I] in
private theorem rank_toMatrix' [DecidableEq J] (L : (J → ℂ) →ₗ[ℂ] (I → ℂ)) :
    (LinearMap.toMatrix' L).rank = finrank ℂ L.range := by
  have h : (LinearMap.toMatrix' L).mulVecLin = L := by
    apply LinearMap.ext
    exact fun v => LinearMap.toMatrix'_mulVec L v
  change finrank ℂ (LinearMap.toMatrix' L).mulVecLin.range = _
  rw [h]

theorem isOpen_dense_derivative_rank {F : Vec d → Vec n}
    (ho : IsOpen U) (hc : IsPreconnected U) (ha : AnalyticOnNhd ℂ F U)
    (hk : ∃ t ∈ U, k ≤ finrank ℂ (fderiv ℂ F t).toLinearMap.range) :
    IsOpen {t : U | k ≤ finrank ℂ (fderiv ℂ F t).toLinearMap.range} ∧
      Dense {t : U | k ≤ finrank ℂ (fderiv ℂ F t).toLinearMap.range} := by
  let A := fun t => LinearMap.toMatrix' (fderiv ℂ F t).toLinearMap
  have he (t) : (A t).rank = finrank ℂ (fderiv ℂ F t).toLinearMap.range := rank_toMatrix' _
  have hm (i j) : AnalyticOnNhd ℂ (fun t => A t i j) U := by
    intro t ht
    let v : Vec d := Pi.single j 1
    have hv : AnalyticAt ℂ (fun y => fderiv ℂ F y v) t :=
      ((ContinuousLinearMap.apply ℂ (Vec n) v).analyticAt _).comp (ha t ht).fderiv
    exact analyticAt_pi_iff.mp hv i
  have hmax : ∃ t ∈ U, k ≤ (A t).rank := by simpa only [he] using hk
  simpa only [he] using isOpen_dense_analytic_rank ho hc hm hmax

variable {X : Type} [TopologicalSpace X] {M : ProjectiveModel X n}
  {f : Vec d → X} {j : Fin n} {a : Fin r → ℤ} {H : X → Mat r} {B : Vec d → Mat r}

theorem isOpen_dense_flagRank_le_chart_rank (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : (0 : Vec d) ∈ U) (hj : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f t) j ≠ 0)
    (hf : AnalyticOnNhd ℂ (M.chart j ∘ f) U) (hb : HorizontalFrame a (H ∘ f) B) :
    IsOpen {t : U | flagRank a B ≤ finrank ℂ (fderiv ℂ (M.chart j ∘ f) t).toLinearMap.range} ∧
      Dense {t : U | flagRank a B ≤ finrank ℂ (fderiv ℂ (M.chart j ∘ f) t).toLinearMap.range} := by
  have h := frequently_flagRank_le_chart_rank (H := H) hj (hf 0 hu) hb.analytic hb.flags
  obtain ⟨t, ht, hU⟩ := (h.and_eventually (ho.mem_nhds hu)).exists
  exact isOpen_dense_derivative_rank ho hc hf ⟨t, hU, ht⟩

/-- A full flag derivative at the center forces immersion of
the base plot on a dense open subset of the connected patch. -/
theorem isOpen_dense_immersed_of_flagKernel (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : (0 : Vec d) ∈ U) (hj : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (f t) j ≠ 0)
    (hf : AnalyticOnNhd ℂ (M.chart j ∘ f) U) (hb : HorizontalFrame a (H ∘ f) B)
    (hk : flagKernel a B ⊆ {0}) :
    IsOpen {t : U | Function.Injective (fderiv ℂ (M.chart j ∘ f) t)} ∧
      Dense {t : U | Function.Injective (fderiv ℂ (M.chart j ∘ f) t)} := by
  have h := isOpen_dense_flagRank_le_chart_rank ho hc hu hj hf hb
  rw [flagRank_eq_dim hb.flags.self_of_nhds.1 hk] at h
  have he (L : Vec d →L[ℂ] Vec n) : d ≤ finrank ℂ L.toLinearMap.range ↔ Function.Injective L := by
    change d ≤ finrank ℂ L.toLinearMap.range ↔ Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have hs : finrank ℂ (Vec d) = d := by simp [Vec]
    have hd := L.toLinearMap.finrank_range_add_finrank_ker
    rw [hs] at hd
    omega
  simpa only [he] using h

private theorem analytic_inverse_at {t : Vec d}
    (ha : ∀ i j, AnalyticAt ℂ (fun y => B y i j) t) (hn : (B t).det ≠ 0) (i j : Fin r) :
    AnalyticAt ℂ (fun y => (B y)⁻¹ i j) t := by
  let C := fun u : Vec d => B (t + u)
  have hc (i j) : AnalyticAt ℂ (fun u => C u i j) 0 :=
    (ha i j).comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero t)
  have hh := analytic_inverse_frame hc (by simpa only [C, add_zero] using hn) i j
  have hs : AnalyticAt ℂ (fun u : Vec d => u - t) t := analyticAt_id.fun_sub analyticAt_const
  simpa only [C, Function.comp_def, add_sub_cancel] using hh.comp_of_eq hs (sub_self t)

/-- On a connected patch of adapted frames any lower bound attained
by the differential rank of the flag holds on a dense open subset. -/
theorem isOpen_dense_flagRank (ho : IsOpen U) (hc : IsPreconnected U)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) U) (hn : ∀ t ∈ U, (B t).det ≠ 0)
    (hk : ∃ t ∈ U, k ≤ flagRank a (fun s => B (t + s))) :
    IsOpen {t : U | k ≤ flagRank a (fun s => B (t.val + s))} ∧
      Dense {t : U | k ≤ flagRank a (fun s => B (t.val + s))} := by
  let A := fun t => LinearMap.toMatrix' (flagDerivative a (fun s => B (t + s)))
  have he (t) : (A t).rank = flagRank a (fun s => B (t + s)) := rank_toMatrix' _
  have hm (ij : lowerEntries a) (l : Fin d) : AnalyticOnNhd ℂ (fun t => A t ij l) U := by
    let i := ij.val.1
    let j := ij.val.2
    let v : Vec d := Pi.single l 1
    have hv (t) : A t ij l = ∑ b, (B t)⁻¹ i b * fderiv ℂ (fun u => B u b j) t v := by
      change ∑ b, (B (t + 0))⁻¹ i b * fderiv ℂ (fun u => B (t + u) b j) 0 v = _
      rw [add_zero]
      apply Finset.sum_congr rfl
      intro b _
      rw [fderiv_comp_add_left (f := fun u => B u b j), add_zero]
    simp_rw [hv]
    intro t ht
    refine Finset.analyticAt_fun_sum _ fun b _ => ?_
    exact (analytic_inverse_at (fun i j => ha i j t ht) (hn t ht) i b).fun_mul
      (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (ha b j t ht).fderiv)
  have hmax : ∃ t ∈ U, k ≤ (A t).rank := by simpa only [he] using hk
  simpa only [he] using isOpen_dense_analytic_rank ho hc hm hmax

/-- The maximal flag rank on this piece is attained on any dense
subset of its parameters, for example the immersion locus. -/
theorem exists_max_flagRank_on_dense (ho : IsOpen U) (hc : IsPreconnected U) (hu : U.Nonempty)
    (ha : ∀ i j, AnalyticOnNhd ℂ (fun t => B t i j) U) (hn : ∀ t ∈ U, (B t).det ≠ 0)
    {S : Set U} (hs : Dense S) :
    ∃ u ∈ S, ∀ t ∈ U, flagRank a (fun s => B (t + s)) ≤ flagRank a (fun s => B (u.val + s)) := by
  classical
  let R := fun t => flagRank a (fun s => B (t + s))
  let P := fun k => ∃ t ∈ U, R t = k
  have hR (t) : R t ≤ (lowerEntries a).card := flagRank_le_lowerEntries _ _
  obtain ⟨t, ht⟩ := hu
  obtain ⟨v, hv, he⟩ := Nat.findGreatest_spec (hR t) (show P (R t) from ⟨t, ht, rfl⟩)
  have h := isOpen_dense_flagRank (a := a) (k := R v) ho hc ha hn ⟨v, hv, le_rfl⟩
  obtain ⟨u, hus, hru⟩ := hs.exists_mem_open h.1 ⟨⟨v, hv⟩, le_refl (R v)⟩
  change R v ≤ R u.val at hru
  refine ⟨u, hus, fun w hw => le_trans ?_ hru⟩
  change R w ≤ R v
  rw [he]
  exact Nat.le_findGreatest (hR w) (show P (R w) from ⟨w, hw, rfl⟩)

end ZilberPink.Coordinates
