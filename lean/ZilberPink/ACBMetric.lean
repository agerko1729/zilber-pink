import ZilberPink.ACBDisk

/-!
# Boundedness of the Hodge projections

Individual Hodge masses of real vectors are bounded
at a puncture in a single marking. The polarization
Cauchy inequality controls entries of every projection
by masses of coordinate vectors and their pairing duals.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Matrix Filter Set FixedPart SplitAnalytic FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {H : ℂ → Mat r}

theorem HorizontalDisk.mass_bound (h : HorizontalDisk w a Q H) (v : Vec r) (hr : star v = v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ p, mass w a Q (H z) v p ≤ C := by
  by_cases hn : v = 0
  · refine ⟨0,le_rfl,Eventually.of_forall fun z p => ?_⟩
    simp [mass,hn,component_eq]
  obtain ⟨J⟩ := exists_layers w a
  obtain ⟨e,he,hD⟩ := J.exists_good_pencil
  obtain ⟨m,hm,hu⟩ := eventually_le_negative (h.near.mono fun _ hz => disk_potential hz hD hr hn)
  let C := (-m)^(-e⁻¹)
  have hC : 0 ≤ C := Real.rpow_nonneg (neg_pos.mpr hm).le _
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,h] with z hz hb p
  let t := (J.pencil e he).total Q (H z) v
  have ht : 0 < t := (hD _ _ hb.1 v hr hn).1
  change -(t^(-e)) ≤ m at hz
  have ht' : t ≤ C := calc
    t = (t^(-e))^(-e⁻¹) := by rw [← Real.rpow_mul ht.le, neg_mul_neg, mul_inv_cancel₀ he.ne', Real.rpow_one]
    _ ≤ C := Real.rpow_le_rpow_of_nonpos (neg_pos.mpr hm) (by linarith only [hz])
      (neg_nonpos.mpr (inv_nonneg.mpr he.le))
  by_cases hp : mass w a Q (H z) v p = 0
  · rwa [hp]
  obtain ⟨i,rfl⟩ := label_of_mass hp
  apply le_trans _ ht'
  rw [show t = _ from J.total_eq he hb.1 hr]
  exact Finset.single_le_sum (fun p _ => mass_nonneg hb.1 v p) (J.center i)

private theorem pairing_swap (hB : Polarized w a Q B) (v u : Vec r) :
    pairing Q v u = (-1 : ℂ) ^ w * pairing Q u v := by
  unfold pairing
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB.parity j i]
  push_cast
  ac_rfl

private theorem pairing_star (v u : Vec r) :
    star (pairing Q v u) = pairing Q (star v) (star u) := by
  simp only [pairing, star_sum, star_mul', star_ratCast, Pi.star_apply]

private theorem weil_term_star (hB : Polarized w a Q B) (p : ℤ) (u v : Vec r) :
    star (Complex.I ^ (2 * p - w) * pairing Q v (star u)) =
      Complex.I ^ (2 * p - w) * pairing Q u (star v) := by
  have hs : (-1 : ℂ) ^ (2 * p - w) * (-1 : ℂ) ^ w = 1 := by
    rw [← zpow_add₀ (by simp), sub_add_cancel, _root_.zpow_mul, zpow_two, neg_mul_neg, one_mul, _root_.one_zpow]
  have he : star (Complex.I ^ (2 * p - w)) * (-1 : ℂ) ^ w = Complex.I ^ (2 * p - w) := by
    rw [star_zpow₀, Complex.star_def, Complex.conj_I, ← neg_one_mul Complex.I,
      mul_zpow, mul_right_comm, hs, one_mul]
  rw [star_mul', pairing_star, star_star, pairing_swap hB, ← mul_assoc, he]

noncomputable def dualVector (Q : Matrix (Fin r) (Fin r) ℚ) (i : Fin r) : Vec r :=
  ((Q⁻¹).map (algebraMap ℚ ℂ)).mulVec (Pi.single i 1)

theorem star_dualVector (Q : Matrix (Fin r) (Fin r) ℚ) (i : Fin r) : star (dualVector Q i) = dualVector Q i := by
  ext j
  simp [dualVector]

theorem pairing_dualVector (hQ : Q.det ≠ 0) (i : Fin r) (u : Vec r) : pairing Q u (dualVector Q i) = u i := by
  rw [pairing_eq_dotProduct,dualVector,mulVec_mulVec,← Matrix.map_mul,
    Q.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hQ)]
  rw [Matrix.map_one _ (map_zero _) (map_one _),one_mulVec,dotProduct_single_one]

theorem entry_sq_le_mass (hB : Polarized w a Q B) (v : Vec r) (p : ℤ) (i : Fin r) :
    ‖hodgeComponent a B v p i‖^2 ≤ mass w a Q B (dualVector Q i) p * mass w a Q B v p := by
  let t := hodgeComponent a B v p
  let u := dualVector Q i
  have hx := weighted_cross_bound hB {p+1} (fun _ => 1) u (fun _ => t) (by
    intro q hq
    rw [Finset.mem_singleton.mp hq,add_sub_cancel_right]
    exact hodgeComponent_mem ..)
  simp only [Finset.sum_singleton,Complex.ofReal_one,one_mul,one_pow,add_sub_cancel_right] at hx
  have ht : cross w (p+1) Q u t = 2 * (Complex.I^(2*(p+1)-w) * t i) := by
    simp only [cross, LinearMap.coe_mk, AddHom.coe_mk, weil_term_star hB, u, star_dualVector,
      pairing_dualVector hB.nondegenerate]
    exact (two_mul _).symm
  rw [ht,norm_mul,norm_mul,norm_zpow,Complex.norm_I,_root_.one_zpow,one_mul] at hx
  rw [show ‖(2:ℂ)‖ = 2 by norm_num] at hx
  change ‖t i‖^2 ≤ energy w p Q (hodgeComponent a B u p) * energy w p Q t
  nlinarith only [hx]

noncomputable def parts (a : Fin r → ℤ) (B : Mat r) (p : ℤ) := projector a B p - projector a B (p+1)

theorem parts_apply (a : Fin r → ℤ) (B : Mat r) (p : ℤ) (v : Vec r) :
    (parts a B p).mulVec v = hodgeComponent a B v p := by
  rw [parts,sub_mulVec,component_eq]

theorem HorizontalDisk.parts_bound (h : HorizontalDisk w a Q H) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ p, ‖parts a (H z) p‖ ≤ C := by
  classical
  have hh (i j : Fin r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ p, ‖parts a (H z) p i j‖ ≤ C := by
    let v : Vec r := Pi.single j 1
    have hv : star v = v := by ext k; simp [v,Pi.single_apply,apply_ite]
    obtain ⟨L,hL,hl⟩ := h.mass_bound (dualVector Q i) (star_dualVector Q i)
    obtain ⟨M,hM,hm⟩ := h.mass_bound v hv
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

end ZilberPink.Coordinates.PuncturedLine
