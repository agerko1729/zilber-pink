import ZilberPink.BBTLegendreClasses
import ZilberPink.MTQuotient

/-!
# Holomorphic j-coordinates from a projected filtration line
-/

namespace ZilberPink.Legendre.Modular

open Coordinates UpperCharts Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} (P : MTQuotient r 2) (a : Fin r → ℤ)

/-- The first filtration step maps onto the line of the elliptic flag. -/
def Displays (C : Mat r) (B : Flags) : Prop :=
  P.q.mulVec '' step a C 1 = step label B.val 1

def projectedJ (C : Mat r) : ℂ := by
  classical
  exact if h : ∃ B, Displays P a C B then frameJ h.choose.val else 0

variable {P a} {B : Flags} {C : Mat r}

theorem Displays.projectedJ (h : Displays P a C B) : Modular.projectedJ P a C = frameJ B.val := by
  have he : ∃ B, Displays P a C B := ⟨B,h⟩
  unfold Modular.projectedJ
  rw [dif_pos he]
  have hh := (steps_iff_slope he.choose.property B.property).mp
    (same_steps he.choose.property.1 B.property.1 (he.choose_spec.symm.trans h))
  simp only [frameJ,hh]

theorem Displays.translated {e : RationalChange r} {f : RationalChange 2} {D : Mat r}
    (h : Displays P a C B) (hr : P.Respects e.l) (he : P.l e.l = f.l)
    (hf : f ∈ level) (hs : step a D 1 = e.l.mulVec '' step a C 1) :
    Modular.projectedJ P a D = Modular.projectedJ P a C := by
  have hd : Displays P a D (f.moveFrame hf.2 B) := by
    change P.q.mulVec '' step a D 1 = step label (f.l*B.val) 1
    rw [hs,show step label (f.l*B.val) 1 = f.l.mulVec '' step label B.val 1 from columnSpace_mul ..,← h,image_image,image_image]
    unfold MTQuotient.Respects at hr
    simp only [Matrix.mulVec_mulVec,hr,he]
  exact hd.projectedJ.trans ((frameJ_mul hf B.property).trans h.projectedJ.symm)

private theorem in_line (B : Flags) (v : Vec 2) :
    v ∈ step label B.val 1 ↔ v 0 = UpperCharts.slope B.val * v 1 :=
  step_one_frame B.property.1 (div_mul_cancel₀ _ (upper_column B.property).1).symm v

/-- Choose a single vector in the filtered coordinate space whose
projection is nonzero at the center. It works on nearby frames. -/
theorem Displays.extension (h : Displays P a C B) :
    ∃ H : Mat r → ℂ, AnalyticAt ℂ H C ∧
      ∀ᶠ D in 𝓝 C, (∃ A, Displays P a D A) → H D = Modular.projectedJ P a D := by
  have hv : ![UpperCharts.slope B.val,1] ∈ P.q.mulVec '' step a C 1 := by
    rw [h,in_line]
    simp
  obtain ⟨_,⟨v,hv,rfl⟩,he⟩ := hv
  let L : Mat r →ₗ[ℂ] Vec 2 :=
    { toFun := fun D => P.q.mulVec (D.mulVec v)
      map_add' := fun D E => by rw [Matrix.add_mulVec,Matrix.mulVec_add]
      map_smul' := fun c D => by rw [Matrix.smul_mulVec,Matrix.mulVec_smul]; rfl }
  have ha : AnalyticAt ℂ L C := (LinearMap.toContinuousLinearMap L).analyticAt C
  have hn : L C 1 ≠ 0 := by change P.q.mulVec (C.mulVec v) 1 ≠ 0; simp [he]
  let s := fun D => L D 0 / L D 1
  have hs : AnalyticAt ℂ s C := (analyticAt_pi_iff.mp ha 0).div (analyticAt_pi_iff.mp ha 1) hn
  have ht (D : Mat r) (A : Flags) (hD : Displays P a D A) (hd : L D 1 ≠ 0) :
      s D = UpperCharts.slope A.val := by
    apply (div_eq_iff hd).mpr
    apply (in_line A _).mp
    rw [← hD]
    exact ⟨D.mulVec v,⟨v,hv,rfl⟩,rfl⟩
  have hpos : 0 < (s C).im := by rw [ht C B h hn]; exact (upper_column B.property).2
  refine ⟨fun D => Delta.J (s D) + 768,((Delta.modular_J.analytic _ hpos).comp hs).add analyticAt_const,?_⟩
  filter_upwards [(analyticAt_pi_iff.mp ha 1).continuousAt.eventually_ne hn] with D hD he
  obtain ⟨A,hA⟩ := he
  rw [hA.projectedJ,frameJ,ht D A hA hD]

end
end ZilberPink.Legendre.Modular
