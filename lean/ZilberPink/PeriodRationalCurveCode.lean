import ZilberPink.PeriodRationalRelation
import ZilberPink.PeriodRationalRegular

/-!
# Encoding the periods represented on an auxiliary curve

Periods carried by the curve are classified by their nonempty
finite sets of representatives. The associated moment map is
generically regular under every irreducible regular precomposition.
-/

namespace ZilberPink.Coordinates

open Set Function AffineTest

def ProjectiveModel.GenericallyRegular {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    {n m : ℕ} (M : ProjectiveModel X n) (N : ProjectiveModel T m) (f : X → T) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ (W : Set X) (hw : IsOpen W), W.Nonempty ∧ W ⊆ U ∧ (M.restrictOpen hw).RegularInCharts N (f ∘ Subtype.val)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ) (hp : V.data.p (whole X) = 1)
    (A : M.SurjectiveCurve)

include hs hl hp in
theorem exists_curve_code :
    ∃ (d : ℕ) (c : FlagQuotient V.label Γ → Ambient.Space (d+1)),
      InjOn c (range (V.chosenPeriodMap hΓ ∘ A.f)) ∧
      ∀ {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
        {f : Y → X}, N.RegularInCharts M f → N.GenericallyRegular (Ambient.model (d+1)) (c ∘ V.chosenPeriodMap hΓ ∘ f) := by
  classical
  let P := V.chosenPeriodMap hΓ
  let a := A.C.M.chart A.proj.j
  let R := fun b => (P ∘ A.f) ⁻¹' {b}
  have hr (b) : (R b).Finite := V.finite_chosen_fiber_on_curve hs hΓ hl hp A b
  let F := fun b => ((hr b).image a).toFinset
  have he (b) : ↑(F b) = a '' R b := Set.Finite.coe_toFinset _
  obtain ⟨B,hB⟩ := V.bound_period_fibers_one hs hΓ hl hp.le A.regular
  have hb (b) : (F b).card ≤ B := by
    rw [← ncard_coe_finset,he]
    exact (ncard_image_le (hr b)).trans ((hB b).2.2 (hr b))
  refine ⟨count A.C.n B,code B ∘ F,?_,?_⟩
  · rintro b ⟨u,hu⟩ b' _ hh
    have heq := (code_eq_iff (hb b)).mp hh
    have hv : a u ∈ a '' R b' := by
      rw [← he,← heq,he]
      exact ⟨u,hu,rfl⟩
    obtain ⟨v,hv,hvu⟩ := hv
    have hvu' := A.C.M.eq_of_chart_eq (A.proj.coord_ne v) (A.proj.coord_ne u) hvu
    rw [hvu'] at hv
    exact hu.symm.trans hv
  intro Y _ _ m N f hf U ho hn
  let T : Set (N.Product A.C.M) := {u | P (A.f u.snd) = P (f u.fst)}
  have ht : IsClosed T := V.isClosed_equal_period_one hs hΓ hl (A.regular.comp (N.regular_snd A.C.M))
    (hf.comp (N.regular_fst A.C.M)) hp.le
  obtain ⟨S,hS,hfS⟩ := A.proj.exists_test ht
  exact regular_code (M := N) hS (F ∘ P ∘ f) (fun y => hb (P (f y))) (fun j y hy =>
    (hfS j y hy).trans (he (P (f y))).symm) ho hn

end Variation
end ZilberPink.Coordinates
