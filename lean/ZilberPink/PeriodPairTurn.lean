import ZilberPink.PeriodPairMark
import ZilberPink.PeriodPairOrder
import ZilberPink.PeriodPairPower

/-!
# One convergent radial period controls the first turn of the whole family
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open JointCusp PeriodSymmetry HalfplaneProduct
variable (V : Variation M r) (hΓ : V.monodromyGroup z ≤ Γ) (hQ : Γ ≤ isometries (V.Q z))
    {d : ℕ} {f : Vec d → X}

theorem transported_polarized_mk {u : X} {B : Mat r} (hB : Polarized V.weight V.label (V.Q z) B)
    (h : ∃ γ : Path (M.point u) (M.point z), (V.transportedFrame γ).val = B) :
    PolarizedQuotient.mk Γ ⟨B,hB.mem_polarizedFrames⟩ = V.polarizedPeriodMap hΓ (M.point u) := by
  obtain ⟨γ,hh⟩ := h
  apply PolarizedQuotient.forget_injective Γ
  rw [V.forget_polarizedPeriodMap,M.value_point,V.chosenPeriodMap_eq_class hΓ γ]
  exact congrArg (flagClass V.label Γ) (Subtype.ext hh.symm)

open WeightEstimate JointCusp.Wall

include hQ in
theorem order_of_wallRay (hI : ∀ e ∈ Γ, e.integral) {g : Vec (d+1) → X}
    {H : Vec (d+1) × Vec 0 → Mat r} {e : Fin (d+1) → RationalChange r}
    (h : Pencils V.weight V.label (V.Q z) H (fun i => (e i).l)) (he : e 0 ∈ Γ)
    (hγ : ∀ t ∈ upper (d+1), ∃ γ : Path (M.point (g (down t))) (M.point z),
      (V.transportedFrame γ).val = H (t,0))
    {t : Vec d} (ht : t ∈ upper d) {b : PolarizedQuotient V.weight V.label (V.Q z) Γ}
    (hb : Tendsto (V.polarizedPeriodMap hΓ ∘ M.point ∘ g ∘ wallRay 1 t) atTop (𝓝 b)) :
    IsOfFinOrder (e 0) := by
  let K := fun s : ℂ => H (Fin.cons s t,0)
  have hk : Shift V.weight V.label (V.Q z) K (e 0).l := by
    refine ⟨fun s hs => ?_,fun s hs => ?_,h.real 0,h.isometry 0⟩
    · let u : ℂ → Vec (d+1) × Vec 0 := fun a => (Fin.cons a t,0)
      have ha : AnalyticAt ℂ u s := (analytic_cons analyticAt_id analyticAt_const).prod analyticAt_const
      exact (h.marked (u s) (cons_upper ht hs)).curve ha
    change H (Fin.cons (s+1) t,0) = _
    rw [cons_shift_head]
    exact h.shift _ (cons_upper ht hs) 0
  apply hk.order_of_return hQ hI he hb
  intro y hy hp
  have hu : 0 < ((y:ℂ)*Complex.I).im := by simpa using hy
  have hm := V.transported_polarized_mk hΓ hp (hγ _ (cons_upper ht hu).1)
  simpa only [comp_def,down_head] using hm
end
end ZilberPink.Coordinates.Variation
