import ZilberPink.PlaneBundleGrowth

/-!
# Independently prescribing each coordinate at one point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

namespace Cutoffs

variable (P : Cutoffs A)

open MeasureTheory

theorem prescribe_basis (x : ℂ) : ∃ (a : A.ι) (c : ℂ) (T : Fin r → Current P.system),
    x ∈ A.U a ∧ c ≠ 0 ∧ ∀ j k, P.entries (T j) a x k = c * (1:Mat r) k j := by
  obtain ⟨i,hi⟩ := P.one x
  let a := P.idx i
  have h : x ∈ A.U a := P.supported i (subset_closure (show P.g i x ≠ 0 by rw [hi.self_of_nhds];exact one_ne_zero))
  have hd : ∀ᶠ z in 𝓝 x, D (P.g i) z = 0 :=
    (eventually_eventually_nhds.mpr hi).mono fun _ hh => W_local plus hh
  obtain ⟨B,hB⟩ := Spot.exists_small (A:=plane) hd
  have hs (j : Fin r) (l : P.Index) (z : ℂ) : B.bump z * (P.system (i,j) l).val z = 0 := by
    by_cases hz : z ∈ B.set
    · change B.bump z * (D (P.g i) z * _) = _
      rw [hB hz,zero_mul,mul_zero]
    exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (fun hu => hz (B.supported hu))) _
  have hn : B.test =ᶠ[𝓝 x] 0 := by
    apply notMem_tsupport_iff_eventuallyEq.mp
    exact fun ht => B.selector.away ⟨x,support_divide _ _ _ ht,rfl⟩
  have hm : ∀ᶠ z in 𝓝 x, (B.bump z = 1 ∧ B.test z = 0) ∧ (P.g i z = 1 ∧ z ∈ A.U a) :=
    (B.selector.one.and hn).and (hi.and ((A.opened a).mem_nhds h))

  obtain ⟨E,hE⟩ := Spot.exists_small (A:=plane) hm
  choose T hT using fun j => prescribe (C := P.system) (i,j) B (hs j) E (fun _ hz => (hE hz).1)
  refine ⟨a,∫ z, E.test z ∂plane.area,T,h,E.integral_test_ne,fun j k => ?_⟩
  apply hT j (P.family a k) _ (P.solves_near k h)
  intro z hz
  obtain ⟨hg,ha⟩ := (hE hz).2
  refine ⟨P.solves k ha,?_⟩
  change P.g i z * A.tr a a z k j = _
  rw [hg,A.self a ha,one_mul]

end Cutoffs

end PlaneBundle
end
end ZilberPink.Coordinates
