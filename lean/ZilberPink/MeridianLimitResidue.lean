import ZilberPink.MeridianLimitScale
import ZilberPink.PhysicalIndexConjugate

/-!
# Residues in a split presentation

The calculation at infinity uses the diagonal gauge
of PlaneComparisonInfinity in the reciprocal coordinate.
-/

namespace ZilberPink.Fuchsian.MeridianLimit

open Matrix Coordinates PlaneFlag Infinitesimal LogDegree PlaneVariation Filter Set Physical BoundaryFamily DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {A : ℂ → Mat r} {N : PolMat r}

def factor (q : Pole P) : ℂ := q.elim (-1) (fun z => (poles (P.erase z.val) z.val)⁻¹)

private theorem infinity_identity {B : Mat r} {t : ℂ} (ht : t ≠ 0)
    (h : ∀ i j, A t⁻¹ i j = t^(1+d j-d i) * B i j) :
    scale d t * atInfinity A t = -t⁻¹ • (B * scale d t) := by
  ext i j
  simp only [scale,atInfinity,diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul,h]
  rw [zpow_sub₀ ht,zpow_add₀ ht,zpow_one]
  field_simp [zpow_ne_zero _ ht]

theorem split_local (h : NormalSplit P A d) (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    (q : Pole P) : localResidue A q (factor q • Physical.residues P d N q) := by
  cases q with
  | some p =>
    obtain ⟨B,hb,_,he⟩ := h.finite p.val p.property
    refine ⟨fun z => B (p.val+z),fun _ => 1,hb.comp_of_eq (analyticAt_const.fun_add analyticAt_id) (add_zero _),?_,?_⟩
    · change B (p.val+0) = (poles (P.erase p.val) p.val)⁻¹ • evaluate N p.val
      rw [add_zero,finite_numerator ha p.property hb he,inv_smul_smul₀ ((poles_ne_zero _ _).mpr (by simp))]
    have ht : Tendsto (fun t : ℂ => p.val+t) (𝓝 0) (𝓝 p.val) := by
      simpa using (show Continuous (fun t : ℂ => p.val+t) by fun_prop).tendsto 0
    filter_upwards [nhdsWithin_le_nhds (ht.eventually (eventually_nhdsWithin_iff.mp he)),self_mem_nhdsWithin] with t hv ht
    have ht' : t ≠ 0 := ht
    have hh := hv (show p.val+t ≠ p.val by simpa using ht')
    have hu : deriv (Pole.back (some p)) t = 1 := ((hasDerivAt_id t).const_add p.val).deriv
    refine ⟨by simp,(hasDerivAt_const t (1 : Mat r)).congr_deriv ?_⟩
    rw [pull,hu,one_smul,one_mul,mul_one]
    change 0 = t⁻¹ • B (p.val+t) - A (p.val+t)
    rw [← hh,add_sub_cancel_left,inv_smul_smul₀ ht']
    exact (sub_self _).symm
  | none =>
    obtain ⟨B,hb,_,he⟩ := h.endValue
    refine ⟨fun t => indices d - B t,scale d,analyticAt_const.sub hb,?_,?_⟩
    · change indices d - B 0 = (-1:ℂ) • (top d (P.card-1) N - indices d)
      rw [neg_one_smul,neg_sub,infinity_numerator ha hn hb he]
    filter_upwards [self_mem_nhdsWithin,eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht hv
    have ht' : t ≠ 0 := ht
    have hg : pull (Pole.back (none : Pole P)) A t = atInfinity A t := by
      unfold pull Pole.back atInfinity
      rw [(hasDerivAt_inv ht').deriv]
    refine ⟨?_,(deriv_scale d ht').congr_deriv ?_⟩
    · rw [scale,det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ ht'
    rw [hg,infinity_identity ht' hv,smul_mul_assoc,neg_smul,sub_neg_eq_add,← smul_add,← add_mul,sub_add_cancel]

end
end ZilberPink.Fuchsian.MeridianLimit
