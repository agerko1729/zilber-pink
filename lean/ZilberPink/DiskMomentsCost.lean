import ZilberPink.DiskMomentsPoint
import ZilberPink.DiskMomentsLocal

/-!
# Height per unit of packet mass
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Separation Filter
open scoped Topology
variable {d q : ℕ} {ι : Type*} {E : CoeffField} {T : ι → Set (Vec q)} {π : Fin d → Fin q}
    {U : Set (Vec d)} {b : ℕ}

theorem Realizes.cost (h : Realizes E T π U b) (hb : 0 < b) {C : Cutoff U} {M ρ A R : ℝ}
    (hc : Positive (sym C.f) M ρ) (hρ : 0 < ρ) (hA : 1 ≤ A) (hR : 0 ≤ R)
    (hs : M+A ≤ 2*R*ρ) (i₀ : ι) :
    ∃ (P : Point E q) (H : ℕ), P.val ∈ T i₀ ∧ P.val ∘ π ∈ U ∧ P.heights π H ∧
      ∀ (F : CoeffField) [NumberField F] (hf : P.field ≤ F) (i : ι),
        let μ := P.mass hf {v ∈ T i | v ∘ π ∈ U}
        0 < μ ∧ 1+H+A ≤ 20*b*R*μ := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  let δ := (ρ/b)/2
  have hd : 0 < δ := by positivity
  have hd' : δ < ρ/b := half_lt_self (div_pos hρ hb')
  have hh : δ ≤ 1 := hd'.le.trans ((div_le_one hb').mpr (hc.2.2.1.trans (by exact_mod_cast hb)))
  obtain ⟨P,hP,hU,h₁,h₂⟩ := h.point hc hd hd' i₀
  let H := ⌈2*(M+δ)⌉₊
  have hH : (H:ℝ) ≤ 2*M+3 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*(M+δ) by linarith [hc.1])
    linarith
  refine ⟨P,H,hP,hU,h₁,?_⟩
  intro F hF hf i
  letI := hF
  let μ := P.mass hf {v ∈ T i | v ∘ π ∈ U}
  have hm : ρ/b - δ ≤ μ := h₂ F hf i
  have hm' : ρ ≤ 2*μ*b := (div_le_iff₀ hb').mp (by unfold δ at hm; linarith)
  exact ⟨(sub_pos.mpr hd').trans_le hm,by linarith [hc.1,mul_le_mul_of_nonneg_left hm' hR]⟩

theorem margin {κ ξ : ℝ} (hk : 0 < κ) (hx : 0 < ξ) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ε < ξ ∧ ∀ᶠ v : ℝ in atTop,
      ∀ k, v^κ ≤ k → 20*(v^δ)^2*k^(1-ξ) ≤ k^(1-ε) := by
  let ε := ξ/2
  let δ := κ*ξ/8
  have hp : 2*δ < κ*(ξ-ε) := by unfold ε δ; linarith [mul_pos hk hx]
  have he : ε < ξ := half_lt_self hx
  refine ⟨ε,δ,by positivity,by positivity,he,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),LineApprox.scale_loss 20 hp] with v hv ha k hk'
  have hκ : 0 < k := (Real.rpow_pos_of_pos hv _).trans_le hk'
  have h : 20*(v^δ)^2 ≤ k^(ξ-ε) := calc
    _ = 20*v^(2*δ) := by rw [two_mul,Real.rpow_add hv,pow_two]
    _ ≤ _ := ha
    _ ≤ _ := by rw [Real.rpow_mul hv.le]; exact Real.rpow_le_rpow (by positivity) hk' (sub_nonneg.mpr he.le)
  calc
    _ ≤ k^(ξ-ε)*k^(1-ξ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hκ]; congr 1; ring

end
end ZilberPink.Precision.DiskMoments
