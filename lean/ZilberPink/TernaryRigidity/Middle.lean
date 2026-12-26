import ZilberPink.NCEnergy
import ZilberPink.SpinJetDisk
import ZilberPink.TernaryRigidity.HalfTurns

/-!
# The real middle line of a ternary Hodge structure

Orthogonality to the top ray characterizes the real middle line.
-/

/-!
## Real middle axes for polarized ternary Hodge structures

The half-turn about the real middle line acts as minus the identity
on the highest line. Its axis can be continued from the highest ray
alone, without requiring continuity of a chosen Hodge basis
-/

namespace ZilberPink.Fuchsian.SpinSquare.Middle

open Coordinates Rotation Matrix Set Filter
open HalfTurns (V3 polar turn)
open scoped Topology
noncomputable section

abbrev cast (z : V3 ℝ) : V3 ℂ := fun i => z i
abbrev re (v : V3 ℂ) : V3 ℝ := fun i => (v i).re

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H : Mat 3} {z : V3 ℝ} {v : V3 ℂ}

theorem polar_eq_pairing (Q : Square 3 ℚ) (u v : V3 ℂ) :
    polar (Q.map (algebraMap ℚ ℂ)) u v = pairing Q u v := by
  rw [polar, toBilin'_apply', pairing_eq_dotProduct]

theorem polar_cast (Q : Square 3 ℚ) (u v : V3 ℝ) :
    polar (Q.map (algebraMap ℚ ℂ)) (cast u) (cast v) =
      (polar (Q.map (algebraMap ℚ ℝ)) u v : ℂ) := by
  simp [polar, toBilin'_apply', dotProduct, mulVec, cast]

private theorem star_cast (z : V3 ℝ) : star (cast z) = cast z := by
  ext i
  simp [cast]

private theorem cast_re (hv : star v = v) : cast (re v) = v :=
  funext fun i => Complex.conj_eq_iff_re.mp (congrFun hv i)

theorem positive (h : Polarized 0 a Q H) (hz : cast z ∈ piece a H 0) (hn : z ≠ 0) :
    0 < polar (Q.map (algebraMap ℚ ℝ)) z z := by
  have hc : cast z ≠ 0 := fun he => hn (congrArg re he)
  have hp := h.positive 0 (cast z) hz hc
  rw [star_cast, ← polar_eq_pairing, polar_cast] at hp
  simpa using hp

theorem orthogonal (h : Polarized 0 a Q H) (hz : cast z ∈ piece a H 0) (hv : v ∈ piece a H 1) :
    polar (Q.map (algebraMap ℚ ℂ)) (cast z) v = 0 := by
  rw [polar_eq_pairing]
  exact h.orthogonal 0 1 _ _ hz hv (by decide)

theorem turn_highest (h : Polarized 0 a Q H) (hz : cast z ∈ piece a H 0) (hv : v ∈ piece a H 1) :
    -(turn (Q.map (algebraMap ℚ ℂ)) (cast z)).mulVec v = v := by
  rw [HalfTurns.turn_apply, HalfTurns.spin, HalfTurns.coeff, orthogonal h hz hv]
  simp

theorem exists_axis (h : Polarized 0 a Q H) (hs : Shape a) :
    ∃ z : V3 ℝ, z ≠ 0 ∧ cast z ∈ piece a H 0 ∧ polar (Q.map (algebraMap ℚ ℝ)) z z ≠ 0 := by
  obtain ⟨J⟩ := exists_indices h hs
  have hi := H.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.basis)
  obtain ⟨i, hi'⟩ : ∃ i, H⁻¹ J.j i ≠ 0 := by
    by_contra! he
    have ht := congrFun (congrFun hi J.j) J.j
    simp [mul_apply, he] at ht
  let b : V3 ℂ := Pi.single i 1
  have hb : star b = b := by
    ext j
    by_cases he : i = j <;> simp [b, he]
  let w := hodgeComponent a H b 0
  have hw : star w = w := by
    simp only [w, FixedPart.star_hodgeComponent h, hb, sub_self]
  let z := re w
  have he : cast z = w := cast_re hw
  have hm : cast z ∈ piece a H 0 := he.symm ▸ hodgeComponent_mem a H b 0
  have hn : z ≠ 0 := by
    intro h₀
    have h' : w = 0 := by rw [← he, h₀]; rfl
    have ht := congrFun (congrArg H⁻¹.mulVec h') J.j
    rw [show w = H.mulVec _ from rfl, mulVec_mulVec, hi, one_mulVec, if_pos J.hj,
      mulVec_zero, Pi.zero_apply] at ht
    exact hi' (by simpa only [b, mulVec_single_one] using ht)
  exact ⟨z, hn, hm, (positive h hm hn).ne'⟩

private theorem three_pieces (h : Polarized 0 a Q H) (hs : Shape a) (z : V3 ℝ) :
    let w := hodgeComponent a H (cast z)
    w 0 + w 1 + star (w 1) = cast z := by
  dsimp only
  rw [FixedPart.star_hodgeComponent h, star_cast, zero_sub]
  unfold hodgeComponent
  rw [← mulVec_add, ← mulVec_add]
  refine (congrArg H.mulVec ?_).trans
    (show H.mulVec (H⁻¹.mulVec (cast z)) = cast z by
      rw [mulVec_mulVec, H.mul_nonsing_inv (isUnit_iff_ne_zero.mpr h.basis), one_mulVec])
  ext i
  have he : a i = 0 ∨ a i = 1 ∨ a i = -1 := by have := hs.lo i; have := hs.hi i; omega
  rcases he with he | he | he <;> simp [he]

private theorem spans (h : Polarized 0 a Q H) (hs : Shape a) (hv : v ∈ piece a H 1)
    (hn : v ≠ 0) {u : V3 ℂ} (hu : u ∈ piece a H 1) : ∃ c : ℂ, u = c • v := by
  obtain ⟨J⟩ := exists_indices h hs
  obtain ⟨hi, hj, hk⟩ := J.top h.basis hn hv
  have ht := (FiniteMonodromy.mem_columns h.basis _ _).mp hu
  refine ⟨component H J.i u / component H J.i v, J.ext_vec h.basis ?_ ?_ ?_⟩
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hi]
  · rw [map_smul, hj, smul_zero]
    exact ht J.j (by simp [J.hj])
  rw [map_smul, hk, smul_zero]
  exact ht J.k (by simp [J.hk])

private theorem denominator (h : Polarized 0 a Q H) (hv : v ∈ piece a H 1) (hn : v ≠ 0) :
    pairing Q v (star v) ≠ 0 := by
  intro he
  have hp := h.positive 1 v hv hn
  rw [he, mul_zero, Complex.zero_re] at hp
  exact lt_irrefl _ hp

private def upper (Q : Square 3 ℚ) (z : V3 ℝ) (v : V3 ℂ) :=
  (pairing Q (cast z) (star v) / pairing Q v (star v)) • v

/-- Remove the projection onto the highest line and its conjugate. -/
def project (Q : Square 3 ℚ) (z : V3 ℝ) (v : V3 ℂ) : V3 ℝ :=
  re (cast z - upper Q z v - star (upper Q z v))

theorem project_mem (h : Polarized 0 a Q H) (hs : Shape a)
    (hv : v ∈ piece a H 1) (hn : v ≠ 0) (z : V3 ℝ) : cast (project Q z v) ∈ piece a H 0 := by
  let w := hodgeComponent a H (cast z)
  have hw (i) : w i ∈ piece a H i := hodgeComponent_mem ..
  have he : w 0 + w 1 + star (w 1) = cast z := three_pieces h hs z
  have hv' := h.realForm 1 v hv
  have ha := h.orthogonal _ _ _ _ (hw 0) hv' (by decide)
  have hb := h.orthogonal _ _ _ _ (h.realForm _ _ (hw 1)) hv' (by decide)
  obtain ⟨c, hc⟩ := spans h hs hv hn (hw 1)
  have hp : pairing Q (cast z) (star v) = c * pairing Q v (star v) := by
    rw [← he, pairing_eq_dotProduct, add_dotProduct, add_dotProduct,
      ← pairing_eq_dotProduct, ← pairing_eq_dotProduct, ← pairing_eq_dotProduct,
      ha, hb, zero_add, add_zero, hc, pairing_eq_dotProduct, smul_dotProduct, smul_eq_mul,
      ← pairing_eq_dotProduct]
  have hu : upper Q z v = w 1 := by
    rw [upper, hp, mul_div_cancel_right₀ _ (denominator h hv hn), hc]
  have ht : cast z - w 1 - star (w 1) = w 0 := by rw [← he]; abel
  have hr : star (w 0) = w 0 := by
    simp only [w, FixedPart.star_hodgeComponent h, star_cast, sub_self]
  rw [project, hu, ht, cast_re hr]
  exact hw 0

theorem project_self (h : Polarized 0 a Q H) (hz : cast z ∈ piece a H 0) (hv : v ∈ piece a H 1) :
    project Q z v = z := by
  have he := h.orthogonal _ _ _ _ hz (h.realForm _ _ hv) (by decide)
  simp only [project, upper, he, zero_div, zero_smul, star_zero, sub_zero]
  rfl

theorem continuousAt_project (h : Polarized 0 a Q H)
    (hv : v ∈ piece a H 1) (hn : v ≠ 0) (z : V3 ℝ) : ContinuousAt (project Q z) v := by
  have hp : Continuous (fun t : V3 ℂ => pairing Q (cast z) (star t)) := by
    unfold pairing; fun_prop
  have hq : Continuous (fun t : V3 ℂ => pairing Q t (star t)) := by
    unfold pairing; fun_prop
  have hu : ContinuousAt (upper Q z) v :=
    (hp.continuousAt.div hq.continuousAt (denominator h hv hn)).smul continuousAt_id
  have hr : Continuous re := by unfold re; fun_prop
  exact hr.continuousAt.comp ((continuousAt_const.sub hu).sub hu.star)

/-- Near a regular ray the projection gives representatives tending to
the prescribed axis. Only regular fibers are asserted to carry it. -/
theorem nearby {H : ℂ → Mat 3} {v : ℂ → V3 ℂ} {x : ℂ}
    (h : MovingRay a Q (H x) v x) (hz : cast z ∈ piece a (H x) 0) (hn : z ≠ 0) :
    Tendsto (fun t => project Q z (v t)) (𝓝 x) (𝓝 z) ∧
    ∀ᶠ t in 𝓝 x, MovingRay a Q (H t) v t →
      let u := project Q z (v t)
      u ≠ 0 ∧ cast u ∈ piece a (H t) 0 ∧ polar (Q.map (algebraMap ℚ ℝ)) u u ≠ 0 := by
  have ht := (continuousAt_project h.polarized h.highest h.nonzero z).tendsto.comp
    h.analytic.continuousAt.tendsto
  rw [project_self h.polarized hz h.highest] at ht
  refine ⟨ht, ?_⟩
  filter_upwards [ht.eventually (eventually_ne_nhds hn)] with t hu ha
  have hm := project_mem ha.polarized ha.shape ha.highest ha.nonzero z
  exact ⟨hu, hm, (positive ha.polarized hm hu).ne'⟩

end
end ZilberPink.Fuchsian.SpinSquare.Middle

/-!
## Recovering the real middle line from the highest ray

A real vector orthogonal to the highest ray is also orthogonal
to its conjugate. The middle projection therefore leaves it fixed
-/

namespace ZilberPink.Fuchsian.SpinSquare.Middle
open Coordinates Rotation
open HalfTurns (V3)
noncomputable section
variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {H : Mat 3} {v : ℂ → V3 ℂ} {x : ℂ} {u w : V3 ℝ}

theorem mem_of_orthogonal (h : MovingRay a Q H v x) (hu : pairing Q (cast u) (v x) = 0) :
    cast u ∈ piece a H 0 := by
  have hc : pairing Q (cast u) (star (v x)) = 0 := by
    simpa [pairing, star_sum, star_mul', cast] using congrArg star hu
  have he : project Q u (v x) = u := by
    simp only [project, upper, hc, zero_div, zero_smul, star_zero, sub_zero]
    rfl
  rw [← he]
  exact project_mem h.polarized h.shape h.highest h.nonzero u

theorem proportional (h : Polarized 0 a Q H) (hs : Shape a)
    (hu : cast u ∈ piece a H 0) (hw : cast w ∈ piece a H 0) (hn : u ≠ 0) (hm : w ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧ w = c • u := by
  obtain ⟨J⟩ := exists_indices h hs
  have he (z : V3 ℝ) (hz : cast z ∈ piece a H 0) :
      component H J.i (cast z) = 0 ∧ component H J.k (cast z) = 0 := by
    have hk := (FiniteMonodromy.mem_columns h.basis _ _).mp hz
    exact ⟨hk J.i (by simp [J.hi]), hk J.k (by simp [J.hk])⟩
  obtain ⟨hi, hk⟩ := he u hu
  obtain ⟨hi', hk'⟩ := he w hw
  have h₀ : component H J.j (cast u) ≠ 0 := by
    intro hj
    have hh : cast u = 0 := J.ext_vec h.basis (by simp [hi]) (by simp [hj]) (by simp [hk])
    exact hn (congrArg re hh)
  let d := component H J.j (cast w) / component H J.j (cast u)
  have hd : cast w = d • cast u := by
    apply J.ext_vec h.basis
    · rw [map_smul, hi, smul_zero, hi']
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h₀]
    rw [map_smul, hk, smul_zero, hk']
  have hr : w = d.re • u := by
    funext i
    simpa [cast, smul_eq_mul, Complex.mul_re] using congrArg Complex.re (congrFun hd i)
  exact ⟨d.re, fun h => hm (by rw [hr, h, zero_smul]), hr⟩

theorem proportional_of_orthogonal (h : MovingRay a Q H v x) (hn : u ≠ 0) (hm : w ≠ 0)
    (hu : pairing Q (cast u) (v x) = 0) (hw : pairing Q (cast w) (v x) = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ w = c • u :=
  proportional h.polarized h.shape (mem_of_orthogonal h hu) (mem_of_orthogonal h hw) hn hm

end
end ZilberPink.Fuchsian.SpinSquare.Middle
