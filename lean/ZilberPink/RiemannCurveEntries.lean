import ZilberPink.RiemannMomentGrowth
import ZilberPink.AAGCurveProjection

/-!
# Pullback of the affine coordinates of a curve along a continuous map over the line
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Coordinates
variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
    {P : Finset ℂ} (C : N.CurveProjection P)

def project := (AffineLine.classicalLine P).symm ∘ C.regular.onPoints

theorem exists_curve_sheets : Nonempty (Sheets (project C)) := by
  obtain ⟨z,hz⟩ := P.finite_toSet.exists_notMem
  let t : punctured P := ⟨z,hz⟩
  refine exists_sheets (C.cover.homeomorph_comp _) t ((C.finite (AffineLine.classicalLine P t)).subset ?_)
  intro x hx
  exact (AffineLine.classicalLine P).symm.injective
    (hx.trans ((AffineLine.classicalLine P).symm_apply_apply _).symm)

variable {Ω : Type} [TopologicalSpace Ω] {π : Ω → punctured P} (S : Sheets π)
    {f : Ω → N.Points} (hc : Continuous f) (he : ∀ x, project C (f x) = π x)

include hc he in
theorem controlled_entry (j : Fin n) : S.Controlled (fun x => N.chart C.j (N.value (f x)) j) := by
  have he' (x) : AffineLine.coord (C.f (N.value (f x))) = (π x).val := congrArg Subtype.val (he x)
  constructor
  · intro x
    obtain ⟨b,hb,ht⟩ := C.local_form (N.value (f x))
    rw [he'] at hb
    have h := (N.eventually_point_iff _ (fun u =>
      N.chart C.j (N.value u) = b (AffineLine.coord (C.f (N.value u))))).mpr ht
    let L := S.A.chart x
    have hl : L.lift (π x).val = x := L.recover (S.A.mem x)
    have hr : (π x).val ∈ L.domain := L.project (S.A.mem x)
    have hk : Tendsto (f ∘ L.lift) (𝓝 (π x).val) (𝓝 (f x)) := by
      simpa only [Function.comp_apply,hl] using (hc.comp L.cont).tendsto (π x).val
    apply (analyticAt_pi_iff.mp hb j).congr
    filter_upwards [hk.eventually h,L.open_domain.eventually_mem hr] with u hu h'
    have hv : (π (L.lift u)).val = u := L.proj _ h'
    simp only [Function.comp_apply,he',hv] at hu
    exact (congrFun hu j).symm
  obtain ⟨p,hp,h⟩ := C.monic j
  refine Moments.monic_grows hp fun x => ?_
  simpa only [he',Sheets.z] using h (N.value (f x))

end
end ZilberPink.RiemannCover
