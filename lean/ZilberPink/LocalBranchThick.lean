import ZilberPink.LocalBranchMinor

/-! # Vanishing of maximal minors to a specified order -/

namespace ZilberPink.ComplexGerms.LocalBranch

open Coordinates Filter Function
open scoped Topology
variable {d k n m : ℕ} {f : Vec d → Vec n} {x : Vec d}
    (P : Vec n →L[ℂ] Vec k) (A : Vec k →L[ℂ] Vec d) (v : Vec d)

theorem analytic_along {z : ℂ} (hf : AnalyticAt ℂ f (x+z • v)) : AnalyticAt ℂ (along f x P A v) z :=
  (analytic_det _).comp (analytic_comp (analytic_comp analyticAt_const
    (hf.fderiv.comp_of_eq (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl)) analyticAt_const)

theorem order_along_iff (hf : AnalyticAt ℂ f x) :
    ((2*k+m:ℕ):ℕ∞) ≤ analyticOrderAt (fun z : ℂ => minor f x (z • ((P,A),v))) 0 ↔
    (m:ℕ∞) ≤ analyticOrderAt (along f x P A v) 0 := by
  have ha : AnalyticAt ℂ (along f x P A v) 0 := analytic_along P A v (by simpa using hf)
  rw [show (fun z : ℂ => minor f x (z • ((P,A),v))) = id^(2*k) * along f x P A v
    from funext (along_scale f x P A v), analyticOrderAt_mul (analyticAt_id.pow _) ha,analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id,nsmul_eq_mul,mul_one,Nat.cast_add,ENat.add_le_add_iff_left (ENat.coe_ne_top _)]

theorem thick_iff (hf : AnalyticAt ℂ f x) :
    Thick k m f x ↔ ∀ (P : Vec n →L[ℂ] Vec k) (A : Vec k →L[ℂ] Vec d) (v : Vec d),
      (m:ℕ∞) ≤ analyticOrderAt (along f x P A v) 0 := by
  rw [Thick,deep_iff (analytic_minor hf)]
  exact ⟨fun h P A v => (order_along_iff P A v hf).mp (h ((P,A),v)),fun h ⟨⟨P,A⟩,v⟩ =>
    (order_along_iff P A v hf).mpr (h P A v)⟩

theorem thick_zero (hf : AnalyticAt ℂ f x) : Thick k 0 f x :=
  (thick_iff hf).mpr fun _ _ _ => zero_le

theorem Thick.mono {l : ℕ} (h : Thick k m f x) (hf : AnalyticAt ℂ f x) (hl : l ≤ m) : Thick k l f x :=
  (thick_iff hf).mpr fun P A v => (ENat.coe_le_coe.mpr hl).trans ((thick_iff hf).mp h P A v)

theorem Thick.attains (h : Thick k m f x) (hf : AnalyticAt ℂ f x) (hn : ¬ Thick k (m+1) f x) :
    ∃ (P : Vec n →L[ℂ] Vec k) (A : Vec k →L[ℂ] Vec d) (v : Vec d), analyticOrderAt (along f x P A v) 0 = (m:ℕ∞) := by
  rw [thick_iff hf] at hn
  push Not at hn
  obtain ⟨P,A,v,hh⟩ := hn
  refine ⟨P,A,v,le_antisymm ?_ ((thick_iff hf).mp h P A v)⟩
  obtain ⟨b,hb⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_lt hh)
  rw [← hb,ENat.coe_lt_coe] at hh
  rw [← hb,ENat.coe_le_coe]
  omega

end ZilberPink.ComplexGerms.LocalBranch
