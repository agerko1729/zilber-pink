import ZilberPink.GaloisFunctionRational
import ZilberPink.GaloisFunctionCovering

/-! Finite covering coordinates under a rational map, including poles at the deleted points. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace PlaneFunction

variable {P Q : Finset ℂ} {n : ℕ} (F : PlaneFunction P Q) (M : Model Q n)

abbrev Pull := BaseChange.Space F.map M.π
abbrev point (t : F.Pull M) := BaseChange.proj F.map M.π t
abbrev sheet (t : F.Pull M) := BaseChange.sheet F.map M.π t

def sheets : Sheets (F.point M) where
  cover := BaseChange.cover F.map M.S.cover
  degree := M.S.degree
  size x := by
    let e := BaseChange.layer F.map M.π x
    letI := (M.S.size (F.map x)).1.to_subtype
    letI := Finite.of_injective _ e.injective
    exact ⟨Set.toFinite _,(show ((F.point M) ⁻¹' {x}).ncard = (M.π ⁻¹' {F.map x}).ncard by simpa using Nat.card_congr e).trans (M.S.size _).2⟩

def coord (N : ℕ) (t : F.Pull M) (i : Fin n) :=
  (F.b.eval (F.point M t).val)^N * M.F.v (F.sheet M t) i

def Fits (N : ℕ) := ∀ i, (F.sheets M).Controlled (fun t => F.coord M N t i)

theorem eventually_fits : ∀ᶠ N : ℕ in atTop, F.Fits M N := by
  apply eventually_all.mpr
  intro i
  let z := fun t : F.Pull M => (F.point M t).val
  have he (t : F.Pull M) : (M.π (F.sheet M t)).val = F.val (z t) := congrArg Subtype.val t.property
  have hg : Grows (F.val ∘ z) (fun t => M.F.v (F.sheet M t) i) := by
    rw [←show (fun t => (M.π (F.sheet M t)).val) = F.val ∘ z from funext he]
    exact (M.F.controlled i).growth.pull _
  filter_upwards [F.growth (fun t => (F.point M t).property) hg] with N hN
  refine ⟨fun t => ?_,hN⟩
  let H := (F.sheets M).A.chart t
  have hx : z t ∈ H.domain := H.project ((F.sheets M).A.mem t)
  have ht : H.lift (z t) = t := H.recover ((F.sheets M).A.mem t)
  obtain ⟨g,ha,hh⟩ := (M.F.controlled i).germ (F.sheet M t)
  rw [he] at ha
  have hl := ((BaseChange.continuous_sheet F.map M.π).continuousAt.comp (H.cont.continuousAt (x:=z t))).tendsto
  have hv : Tendsto (F.sheet M ∘ H.lift) (𝓝 (z t)) (𝓝 (F.sheet M t)) := by simpa only [comp_apply,ht] using hl
  have hp : AnalyticAt ℂ (fun w => (F.b.eval w)^N * g (F.val w)) (z t) :=
    ((analyticAt_id.aeval_polynomial F.b).pow N).mul (ha.comp (F.analytic (F.point M t).property))
  apply hp.congr
  filter_upwards [H.open_domain.eventually_mem hx,hv.eventually hh] with w hw h
  have ek : z (H.lift w) = w := H.proj w hw
  change M.F.v (F.sheet M (H.lift w)) i = g ((M.π (F.sheet M (H.lift w))).val) at h
  change _ = (F.b.eval (z (H.lift w)))^N * M.F.v (F.sheet M (H.lift w)) i
  rw [h,he,ek]

def pull {N : ℕ} (h : F.Fits M N) : Model P n where
  Ω := F.Pull M
  π := F.point M
  S := F.sheets M
  F := ⟨F.coord M N,h,by
    intro x y he hh
    refine Subtype.ext (Prod.ext he (M.F.separates _ _ ?_ ?_))
    · exact x.property.trans ((congrArg F.map he).trans y.property.symm)
    funext i
    have hw := congrFun hh i
    rw [coord,coord,he] at hw
    exact mul_left_cancel₀ (pow_ne_zero _ (F.nonzero _ (F.point M y).property)) hw⟩

end PlaneFunction

end
end ZilberPink.RiemannCover
