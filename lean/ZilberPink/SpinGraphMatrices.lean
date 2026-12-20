import ZilberPink.SpinGraphBranch
import ZilberPink.SpinGraphAxis

/-!
# The relation of flat solution columns on a conic
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {U : UpperCharts (model P)} {B : ℂ → Mat 2}
    {S : Realization U.variation B}

theorem elliptic_ratio (h : FlatForm.Adapted S (fun _ => 1)) (b : Space P) :
    ∀ᶠ t in 𝓝 (coord b), line P t ∈ U.patch b ∧ ((S.C b t)⁻¹) 1 0 ≠ 0 ∧
      tau (S.C b t) = U.value b (line P t) := by
  filter_upwards [h.flat_steps b,S.equation_near b] with t ht hd
  let F := (S.C b t)⁻¹
  have h₁ : F.col 0 ∈ step U.variation.label (U.variation.H b (line P t)) 1 := by
    rw [←ht.2,FlatForm.flat,mul_one]
    exact column_mem_step U.variation.label F 0
  have he : F 0 0 = U.value b (line P t) * F 1 0 := (U.step_variation _ _ _).mp h₁
  have hn : F 1 0 ≠ 0 := by
    intro hh
    have hf : F.det ≠ 0 := by
      rw [show F = (S.C b t)⁻¹ from rfl,det_nonsing_inv,Ring.inverse_eq_inv]
      exact inv_ne_zero hd.1
    exact hf (by rw [det_fin_two,he,hh];ring)
  exact ⟨ht.1,hn,(div_eq_iff hn).mpr he⟩

variable {V : Variation (model P) 3} {A : ℂ → Mat 3}
    (C : Realization V A) (i : Space P) (j : Fin 3) (e : RationalChange 3)

theorem related_ray {t : ℂ} (ht : (C.C i t).det ≠ 0) (h : Conic (ray C i j e t))
    {H : Mat 2} (hd : (H⁻¹) 1 0 ≠ 0) (hs : tau H = raySlope C i j e t) :
    Related j (C.C i t * e.v) H := by
  let G := C.C i t * e.v
  have hi : G.mulVec (ray C i j e t) = (1 : Mat 3).col j := by
    rw [ray,mulVec_mulVec,show G = C.C i t * e.v from rfl,mul_assoc,e.vl,mul_one]
    change (C.C i t * (C.C i t)⁻¹).col j = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht)]
  have ha : (sym H⁻¹).col 0 = ((H⁻¹) 1 0)^2 • axis (tau H) := by
    funext k
    fin_cases k <;> simp [sym,col,axis,tau] <;> field_simp
  intro k hk
  have hc : G.mulVec (axis (raySlope C i j e t)) k = 0 := by
    rw [h.axis,mulVec_smul] at hi
    have hr := congrFun hi k
    have hz : (1 : Mat 3).col j k = 0 := by simp [col,hk]
    rw [hz,Pi.smul_apply,smul_eq_mul] at hr
    exact (mul_eq_zero.mp hr).resolve_left h.2.1
  change G.mulVec ((sym H⁻¹).col 0) k = 0
  rw [ha,hs,mulVec_smul,Pi.smul_apply,hc,smul_zero]

end
end ZilberPink.Fuchsian.SpinSquare
