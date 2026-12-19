import ZilberPink.CollisionBarrier

/-!
# A zero approaching the central line forces power decay

The moving zeros are at the origin of their respective
parallel lines. The punctures on each line may coincide.
-/

namespace ZilberPink.Coordinates.WeightedDisk

open Set Filter Metric
open scoped Topology

variable {Y : Type} [TopologicalSpace Y] {y₀ : Y} {q : Y × ℂ → ℝ} {g : Y × ℂ → ℂ}

structure Absorbs (q : Y × ℂ → ℝ) (g : Y × ℂ → ℂ) (m : ℕ) (y : Y) (t : ℂ) : Prop where
  factor : AnalyticAt ℂ (fun u => g (y,u)) t
  absorbs : ContinuousAt (fun u => q (y,u)^m * ‖g (y,u)‖) t
  continuous : g (y,t) ≠ 0 → ContinuousAt (fun v => q v^m * ‖g v‖) (y,t)
  test : g (y,t) ≠ 0 → Test (fun u => q (y,u)) t
  power : g (y,t) ≠ 0 → Test (fun u => q (y,u)^m) t

theorem decay_of_collision {n : ℕ} (hg : ∀ t, g (y₀,t) = t^n)
    (ha : ∀ᶠ p in 𝓝 (y₀,(0:ℂ)), Absorbs q g (n+1) p.1 p.2)
    (hf : ∃ᶠ y in 𝓝 y₀, g (y,0) ≠ 0 ∧ q (y,0) = 0) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ), q (y₀,t)^(n+1) ≤ C * ‖t‖ := by
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp ha
  obtain ⟨R,hR,hR'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  have hh (y : Y) (hy : y ∈ U) (t : ℂ) (ht : ‖t‖ ≤ R) : Absorbs q g (n+1) y t :=
    hUV (show (y,t) ∈ U ×ˢ V from ⟨hy,hR' (by simpa using ht)⟩)
  let B := fun v => q v^(n+1) * ‖g v‖
  have hc (t : ℂ) (ht : ‖t‖ ≤ R) (hn : t ≠ 0) : ContinuousAt B (y₀,t) :=
    (hh _ (mem_of_mem_nhds hU) t ht).continuous (by rw [hg];exact pow_ne_zero _ hn)
  have hc' (t : ℂ) (ht : t ∈ sphere 0 R) : ContinuousAt B (y₀,t) := by
    have he : ‖t‖ = R := by simpa using ht
    exact hc _ he.le (norm_pos_iff.mp (he.symm ▸ hR))
  have hcont : ContinuousOn (fun t => B (y₀,t)) (sphere 0 R) :=
    fun t ht => ((hc' t ht).comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨D,hD⟩ := ((isCompact_sphere _ _).image_of_continuousOn hcont).bddAbove
  let C := (|D|+1)/R^(n+1)
  have hC : 0 ≤ C := by unfold C; positivity
  have hbound : ∀ᶠ y in 𝓝 y₀, ∀ t ∈ sphere 0 R, B (y,t) ≤ C * R^(n+1) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro t ht
    have he : B (y₀,t) < C * R^(n+1) := by
      unfold C
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
      exact ((hD (mem_image_of_mem _ ht)).trans (le_abs_self _)).trans_lt (lt_add_one _)
    exact ((hc' t ht).eventually (gt_mem_nhds he)).mono fun _ h => h.le
  refine ⟨C,?_⟩
  filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds 0 hR),self_mem_nhdsWithin] with t ht hn
  have ht' : ‖t‖ ≤ R := by simpa using ht
  have hle : B (y₀,t) ≤ C * ‖t‖^(n+1) := by
    by_contra! hgt
    have hlim : ContinuousAt (fun y => B (y,t)) y₀ :=
      (hc t ht' hn).comp_of_eq (f := fun y => (y,t)) (continuousAt_id.prodMk continuousAt_const) rfl
    obtain ⟨y,⟨hgy,hqy⟩,hy,hb,hy'⟩ := (hf.and_eventually
      ((show ∀ᶠ y in 𝓝 y₀, y ∈ U from hU).and (hbound.and (hlim.eventually (lt_mem_nhds hgt))))).exists
    apply hy'.not_ge
    exact collision_bound (Nat.succ_pos n) (fun s hs => (hh y hy s hs).factor)
      (fun s hs => (hh y hy s hs).absorbs) (fun s hs => (hh y hy s hs).power)
      ((hh y hy 0 (by simpa using hR.le)).test hgy) hqy hC (fun s hs => hb s (by simpa using hs)) ht'
  unfold B at hle
  rw [hg,norm_pow,pow_succ' ‖t‖,← mul_assoc] at hle
  exact le_of_mul_le_mul_right hle (pow_pos (norm_pos_iff.mpr hn) _)

end ZilberPink.Coordinates.WeightedDisk
