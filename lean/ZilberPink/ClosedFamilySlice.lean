import ZilberPink.ClosedFamilyLimit
import ZilberPink.ACHNormal

/-! A local holomorphic frame determined by the Hodge projections. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open LowerGauge

variable {B C : Mat r} {H : ℂ → Mat r} {x : ℂ}

def carry (a : Fin r → ℤ) (B : Mat r) (P : ℤ → Mat r) := align a P (parts a B) * B

def read (a : Fin r → ℤ) (B : Mat r) (P : ℤ → Mat r) := B * sliceCoordinates a B (carry a B P)

def LowerAt (a : Fin r → ℤ) (B T : Mat r) :=
  let R := sliceCoordinates a B T
  R.det ≠ 0 ∧ (∀ j k, a k ≤ a j → R j k = (1:Mat r) j k) ∧ ∀ p, step a (B*R) p = step a T p

def Good (a : Fin r → ℤ) (B : Mat r) (P : ℤ → Mat r) :=
  (align a P (parts a B)).det ≠ 0 ∧ AnalyticAt ℂ (sliceCoordinates a B) (carry a B P) ∧
    ∀ᶠ T in 𝓝 (carry a B P), LowerAt a B T

theorem continuous_carry : Continuous (carry a B) :=
  ((continuous_align a).comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem Good.near {P : ℤ → Mat r} (h : Good a B P) : ∀ᶠ T in 𝓝 P, Good a B T := by
  have ha : Continuous (fun T => align a T (parts a B)) := (continuous_align a).comp (continuous_id.prodMk continuous_const)
  exact (ha.matrix_det.continuousAt.eventually_ne h.1).and
    (continuous_carry.continuousAt.eventually (h.2.1.eventually_analyticAt.and h.2.2.eventually_nhds))

theorem Good.self (hB : Polarized w a Q B) : Good a B (parts a B) := by
  simp only [Good,carry,(splits_parts hB).align_self,det_one,one_mul]
  exact ⟨one_ne_zero,analytic_sliceCoordinates a hB.basis,eventually_sliceCoordinates a hB.basis⟩

theorem Good.cont {P : ℤ → Mat r} (h : Good a B P) : ContinuousAt (read a B) P :=
  continuousAt_const.mul (h.2.1.continuousAt.comp continuous_carry.continuousAt)

theorem Good.carried (h : Good a B (parts a C)) (hB : Polarized w a Q B) (hC : Polarized w a Q C) :
    let T := carry a B (parts a C)
    T.det ≠ 0 ∧ ∀ p, step a T p = step a C p := by
  have hd : (carry a B (parts a C)).det ≠ 0 := by rw [carry,det_mul]; exact mul_ne_zero h.1 hB.basis
  exact ⟨hd,steps_eq_of_parts hd hC.basis ((splits_parts hC).parts_align hB h.1)⟩

theorem Good.adapted (h : Good a B (parts a C)) (hB : Polarized w a Q B) (hC : Polarized w a Q C) :
    let F := read a B (parts a C)
    F.det ≠ 0 ∧ ∀ p, step a F p = step a C p := by
  have he := h.2.2.self_of_nhds
  exact ⟨by rw [read,det_mul]; exact mul_ne_zero hB.basis he.1,fun p => (he.2.2 p).trans ((h.carried hB hC).2 p)⟩

theorem analytic_read (hB : Polarized w a Q B)
    (h : ∀ᶠ z in 𝓝 x, Good a B (parts a (H z)) ∧ HorizontalAt w a Q H z) :
    AnalyticAt ℂ (fun z => read a B (parts a (H z))) x := by
  let G := fun z => carry a B (parts a (H z))
  have he : ∀ᶠ z in 𝓝 x, (G z).det ≠ 0 ∧ ∀ p, step a (G z) p = step a (H z) p :=
    h.mono fun _ hh => hh.1.carried hB hh.2.1
  obtain ⟨hg,_,F,hF⟩ := h.self_of_nhds
  have hn : HorizontalFrame a (G ∘ center x) F := by
    refine ⟨hF.analytic,?_,hF.horizontal⟩
    filter_upwards [hF.flags,(tendsto_center x).eventually he] with t hf ht
    exact ⟨hf.1,fun p => (hf.2 p).trans (ht.2 p).symm⟩
  obtain ⟨S,h₀,hS,_⟩ := hn.normalized (by simpa using he.self_of_nhds.1)
  let T := S ∘ offset x
  have ht : T x = G x := by simp [T,h₀]
  have ha : AnalyticAt ℂ S 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (hS.analytic i)
  have hb : AnalyticAt ℂ T x := ha.comp_of_eq (analytic_offset x) (offset_self x)
  have hk : (sliceCoordinates a B ∘ T) =ᶠ[𝓝 x] (sliceCoordinates a B ∘ G) := by
    have hu : ∀ᶠ z in 𝓝 x, LowerAt a B (T z) := hb.continuousAt.eventually (ht.symm ▸ hg.2.2)
    filter_upwards [hu,h,(tendsto_offset x).eventually hS.flags] with z hz hz' hmatch
    have hd := hz'.1.2.2.self_of_nhds
    apply eq_of_lower_step_eq hB.basis hz.1 hd.1 hz.2.1 hd.2.1
    intro p
    have hi : step a (T z) p = step a (G z) p := by simpa only [T,Function.comp_apply,center_offset] using hmatch.2 p
    exact (hz.2.2 p).trans (hi.trans (hd.2.2 p).symm)
  exact HodgeMinors.analytic_left B ((hg.2.1.comp_of_eq hb ht).congr hk)

end
end ZilberPink.Coordinates.ClosedFamily
