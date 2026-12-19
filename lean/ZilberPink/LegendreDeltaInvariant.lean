import ZilberPink.LegendreDeltaIdentity
import ZilberPink.CMInvariant

/-!
# The classical j-invariant in Legendre period coordinates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

/-- The j-invariant of the Legendre parameter, normalized to 1728 at 1/2. -/
def jInvariant (x : ℂ) : ℂ := 256 * (1-x+x^2)^3 / (x^2 * (1-x)^2)

variable {x : ℂ}

theorem jInvariant_S (x : ℂ) : jInvariant (S x) = jInvariant x := by
  unfold jInvariant S
  congr 1 <;> ring

theorem jInvariant_T (h₀ : x ≠ 0) (h₁ : x ≠ 1) : jInvariant (T x) = jInvariant x := by
  have he : 1-T x = -1/(x-1) := by unfold T; field_simp [sub_ne_zero.mpr h₁]; ring
  rw [jInvariant,he,jInvariant,T]
  field_simp [sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₁.symm]
  ring

theorem jInvariant_inv (h₀ : x ≠ 0) (h₁ : x ≠ 1) : jInvariant x⁻¹ = jInvariant x := by
  have he : 1-x⁻¹ = (x-1)/x := by field_simp
  rw [jInvariant,he,jInvariant]
  field_simp [sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₁.symm]
  ring

namespace Delta

theorem g_tau (hx : x ∈ cut) : g (tau x) = 16 * (1-x)^2 / x := by
  have hs : S x ∈ cut := ⟨hx.2,by simpa [S] using hx.1⟩
  rw [← h_neg_inv (tau_upper hx.1 hx.2),← tau_S hx,h_tau hs,S,sub_sub_cancel]

theorem g_tau_add_one (hx : x ∈ cut) : g (tau x+1) = 16 / (x*(x-1)) := by
  have hp := tau_upper hx.1 hx.2
  have ha : AnalyticAt ℂ (fun t => g (tau t+1)) x :=
    (analytic_g (add_one_pos hp)).comp_of_eq ((analytic_tau hx).add analyticAt_const) rfl
  have hb : AnalyticAt ℂ (fun t : ℂ => 16 / (t*(t-1))) x :=
    analyticAt_const.div (analyticAt_id.mul (analyticAt_id.sub analyticAt_const))
      (mul_ne_zero (cut_ne_zero hx) (sub_ne_zero.mpr (cut_ne_one hx)))
  apply eq_of_nonreal ha.continuousAt hb.continuousAt
  refine .of_forall fun t hn => ?_
  have he : g (tau t+1) = g (tau (T t)) := by
    rw [← g_tau_T_add_one (T_im_ne hn),T_T (nonreal_ne_one hn)]
  rw [he,g_tau (cut_nonreal (T_im_ne hn)),T]
  field_simp [nonreal_ne_zero hn,sub_ne_zero.mpr (nonreal_ne_one hn)]
  ring

theorem J_tau (hx : x ∈ cut) : J (tau x) + 768 = jInvariant x := by
  have h₀ := cut_ne_zero hx
  have h₁ := cut_ne_one hx
  rw [J,h_tau hx,g_tau hx,g_tau_add_one hx,jInvariant]
  field_simp [sub_ne_zero.mpr h₁,sub_ne_zero.mpr h₁.symm]
  ring

theorem J_patch (i : Patch) (hx : x ∈ i.region) : J (i.value x) + 768 = jInvariant x := by
  change J (tau (i.arg x)) + 768 = _
  rw [J_tau (i.lands hx)]
  have he {z : ℂ} (hz : z ∈ Patch.left.region) : jInvariant (T z) = jInvariant z := by
    have h₀ : z ≠ 0 := by rintro rfl; simp [Patch.region] at hz
    exact jInvariant_T h₀ (Patch.left_ne hz)
  cases i
  · rfl
  · exact he hx
  exact (he (Patch.S_left hx)).trans (jInvariant_S x)

end Delta
end
end ZilberPink.Legendre
