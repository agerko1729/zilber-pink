import ZilberPink.BoundaryFamilyBranch
import ZilberPink.BoundaryFamilyPull
import ZilberPink.BoundaryFamilyConstant
import ZilberPink.BoundaryPositivityMarked

/-! A moving region can be compared with its central fiber by a
single-valued gauge when all global returns are rational. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Infinitesimal Coordinates DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {Γ : Subgroup (RationalChange r)}

namespace Data

variable (H : Data E r) (g : E → ℂ → ℂ)

def localA (p : E × ℂ) := pull (g p.1) (H.coeff p.1) p.2

variable {H g} {D : Set ℂ} {x : D} {M : Mat r}

theorem Regular.comparison (h : H.Regular s) [PathConnectedSpace D] (ho : IsOpen D)
    (hg : ∀ᶠ y in 𝓝 s, AnalyticOnNhd ℂ (g y) D ∧ MapsTo (g y) D (H.D y))
    (ha : ∀ᶠ y in 𝓝 s, ∀ z ∈ D, AnalyticAt ℂ (H.localA g) (y,z))
    (hr : ∀ᶠ y in 𝓝 s, Returns (H.D y) (H.coeff y) H.x (H.L y) Γ)
    (hx : AnalyticAt ℂ (fun y => g y x.val) s) (hm : H.reaches s (g s x.val) M) :
    ∃ T : ℂ × E → Mat r, (∀ z ∈ D, T (z,s) = 1) ∧ ∀ᶠ y in 𝓝 s, ∀ z ∈ D,
      (T (z,y)).det ≠ 0 ∧ AnalyticAt ℂ T (z,y) ∧
      Between (pull (g s) (H.coeff s)) (pull (g y) (H.coeff y)) (fun t => T (t,y)) z ∧
      ∀ N, Reach D (pull (g s) (H.coeff s)) x.val M z N → H.reaches y (g y z) (T (z,y)*N) := by
  obtain ⟨U,hU,hu,hj⟩ := h.branch hm
  let L := fun y => U (y,g y x.val)
  have hL : AnalyticAt ℂ L s := hU.comp_of_eq (analyticAt_id.prod hx) rfl
  have h₀ : L s = M := hu
  have hM := hm.det h.fibers.self_of_nhds.1 h.det
  have hd : (L s).det ≠ 0 := h₀.symm ▸ hM
  have hv : ∀ᶠ y in 𝓝 s, H.reaches y (g y x.val) (L y) := (continuousAt_id.prodMk hx.continuousAt).eventually hj
  let A := fun p : ℂ × E => H.localA g (s,p.1)
  let B := fun p : ℂ × E => H.localA g (p.2,p.1)
  let J := fun y => L y * M⁻¹
  have he : ∀ᶠ y in 𝓝 s, Returns D (fun z => H.localA g (y,z)) x.val (L y) Γ := by
    filter_upwards [hg,hr,h.fibers,hv] with y hg hr hy hv
    exact (hr.recenter hy.1 hv).pull hg.1 hg.2 hy.1
  have hh := constant_returns hL hd ha he
  have hA := analytic_pull hg.self_of_nhds.1 hg.self_of_nhds.2 h.fibers.self_of_nhds.1
  have hab : ∀ᶠ y in 𝓝 s, ∀ z ∈ D, AnalyticAt ℂ A (z,y) ∧ AnalyticAt ℂ B (z,y) := by
    filter_upwards [ha] with y ha z hz
    exact ⟨(hA z hz).comp_of_eq analyticAt_fst rfl,(ha z hz).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl⟩
  have heq : ∀ᶠ y in 𝓝 s, ∀ γ ∈ (Set.univ : Set (Path x x)),
      returnMatrix (fun z => B (z,y)) γ 1 * J y = J y * returnMatrix (fun z => A (z,y)) γ 1 := by
    filter_upwards [hh,hg,h.fibers,hv] with y hh hg hf hv γ _
    have ht := (hh γ).symm
    unfold framedReturn at ht
    rw [h₀] at ht
    exact intertwines hA (analytic_pull hg.1 hg.2 hf.1) hM (hv.det hf.1 hf.2.1) ht
  have hJ : J s = 1 := by unfold J;rw [h₀,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)]
  obtain ⟨T,hT⟩ := BoundaryPositivity.exists_marked (M:=J) ho generates_all
    (hL.fun_mul analyticAt_const) (by simp [hJ]) hab heq
  refine ⟨T,?_,?_⟩
  · apply BoundaryPositivity.eqOn_of_mark (x:=x) (H:=fun _ => 1) ho hA hA (fun z hz => (hT.self_of_nhds.2 z hz).2.1)
    · intro z _
      simpa [Between] using hasDerivAt_const z (1:Mat r)
    exact hT.self_of_nhds.1.trans hJ
  filter_upwards [hT,hg,h.fibers,hv] with y ht hg hf hv z hz
  refine ⟨(ht.2 z hz).2.2,(ht.2 z hz).1,(ht.2 z hz).2.1,fun N hn => ?_⟩
  have hk := hn.compare ho (fun z hz => (ht.2 z hz).2.1)
  have hx' : T (x.val,y) * M = L y := by
    rw [ht.1,show J y = _ from rfl,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),mul_one]
  rw [hx'] at hk
  exact Reach.trans hf.1 hv (hk.pull hg.1 hg.2 hf.1)

end Data
end
end ZilberPink.Fuchsian.BoundaryFamily
