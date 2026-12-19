import ZilberPink.LowPolynomial
import ZilberPink.NearbyRoots

/-!
# Correcting a negligible polynomial residual
-/

namespace ZilberPink.Precision

open Filter Polynomial

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}

theorem Negligible.of_pow_subpower {x : ℕ → ℂ} {d : ℕ → ℕ}
    (h : Negligible L u g (fun a => x a ^ d a))
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hd : Subpower L d u) : Negligible L u g x := by
  by_contra hn
  obtain ⟨he,hm⟩ := inv_of_not_negligible hn
  apply (not_negligible_iff_inv hu).mpr ⟨he.mono (fun a ha => pow_ne_zero (d a) ha),?_⟩ h
  simpa only [inv_pow] using hm.pow_subpower hu hd

private theorem closest_root (p : Polynomial ℂ) (z : ℂ) :
    ∃ w : ℂ, p.natDegree ≠ 0 → p.IsRoot w ∧
      ‖p.leadingCoeff‖ * ‖z-w‖ ^ p.natDegree ≤ ‖p.eval z‖ := by
  classical
  by_cases hd : p.natDegree = 0
  · exact ⟨z,fun h => (h hd).elim⟩
  have hp : p ≠ 0 := fun h => hd (by rw [h,natDegree_zero])
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root p (degree_ne_of_natDegree_ne hd)
  obtain ⟨w,hw,hmin⟩ := p.roots.toFinset.exists_min_image (fun v => ‖z-v‖)
    ⟨v,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hv)⟩
  refine ⟨w,fun _ => ⟨(mem_roots hp).mp (Multiset.mem_toFinset.mp hw),?_⟩⟩
  by_contra! he
  obtain ⟨y,hy,hr⟩ := Specialization.exists_root_of_small_value p z (norm_nonneg _) he
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hy
  exact hy.not_ge (hmin y (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr)))

theorem exists_nearby_roots {p : ℕ → Polynomial ℂ} {z : ℕ → ℂ}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hd : Subpower L (fun a => (p a).natDegree) u)
    (hl : ¬ Negligible L u g (fun a => (p a).leadingCoeff))
    (hz : Negligible L u g (fun a => (p a).eval (z a))) :
    ∃ w : ℕ → ℂ, Negligible L u g (fun a => z a - w a) ∧ ∀ᶠ a in (L : Filter ℕ), (p a).IsRoot (w a) := by
  choose w hw using fun a => closest_root (p a) (z a)
  have h : ∀ᶠ a in (L : Filter ℕ), (p a).natDegree ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    apply hl
    refine hz.congr (h.mono fun a ha => ?_)
    dsimp only
    rw [eq_C_of_natDegree_eq_zero ha,eval_C,leadingCoeff_C]
  obtain ⟨he,hi⟩ := inv_of_not_negligible hl
  refine ⟨w,Negligible.of_pow_subpower ?_ hu hd,h.mono fun a ha => (hw a ha).1⟩
  apply (hz.mul_moderate hu hi).of_norm_le
  filter_upwards [h,he] with a ha he
  rw [norm_pow,norm_mul,norm_inv,← div_eq_mul_inv,le_div_iff₀ (norm_pos_iff.mpr he),mul_comm]
  exact (hw a ha).2

end ZilberPink.Precision
