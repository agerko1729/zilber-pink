import ZilberPink.ReturnTraceDense
import ZilberPink.GaugeGenericAvoid

/-!
# A holomorphic function with countable values on an arithmetic orbit

The function is constant on the entire arithmetic closure.
The parameter model and envelope follow GaugeGenericAvoid.
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] [T1Space X] {n : ℕ} {M : ProjectiveModel X n}
    [LocallyCompactSpace M.Points]

theorem StableOverAlgebraics.constant_of_countable_values (h : M.StableOverAlgebraics)
    (a : X) {f : X → ℂ} (hf : ∀ z, M.GermAnalytic f z)
    (hc : (range fun σ => f (h.act σ a)).Countable) :
    ∀ b ∈ M.arithmeticClosure {a}, f b = f a := by
  classical
  let Y := h.envelope (ZilberPink.point a)
  let V := range fun σ => f (h.act σ a)
  let D := fun w : ℂ => {z | f z = w}
  have ha : a ∈ (Y : Set X) := M.subset_arithmeticClosure _ (mem_singleton _)
  have hv (w) : IsClosed (M.value ⁻¹' D w) :=
    isClosed_eq (continuous_iff_continuousAt.mpr fun z => (hf (M.value z)).continuousAt) continuous_const
  have hd (w) : M.PlotPrincipal (D w) := by
    intro d g hg
    exact ⟨fun t => f (g t) - w,((hf (g 0)).plot hg).sub analyticAt_const,
      Eventually.of_forall fun _ => sub_eq_zero.symm⟩
  have hm : ∃ w, (Y : Set X) ⊆ D w := by
    by_contra! hn
    let S := M.arithmeticExceptional (Y : Set X) ∪ D '' V
    have hS : S.Countable := (M.arithmeticExceptional_countable _).union (hc.image _)
    obtain ⟨y,hy,he⟩ := M.exists_avoiding_analytic Y hS (by
      rintro T (⟨ht,hu⟩|⟨w,_,rfl⟩)
      · have hh := M.isClosed_of_described ht
        exact ⟨hh.preimage M.continuous_value,M.closure_diff hh hu⟩
      exact ⟨hv w,closure_diff_analytic (PlotPrincipal.analytic (hd w)) (hv w) (hn w)⟩)
    have hh : M.arithmeticClosure {a} = M.arithmeticClosure {y} := by
      rw [M.arithmeticClosure_singleton_eq hy (fun ⟨u,hu,hv⟩ => he ⟨u,.inl hu,hv⟩)]
      exact Subset.antisymm (M.subset_arithmeticClosure _) (M.arithmeticClosure_minimal (h.envelope_defined (ZilberPink.point a)) Subset.rfl)
    obtain ⟨σ,rfl⟩ := h.exists_act_of_closure_eq hh
    exact he ⟨_,.inr (mem_image_of_mem D (mem_range_self σ)),rfl⟩
  obtain ⟨w,hw⟩ := hm
  exact fun b hb => (hw hb).trans (hw ha).symm

end ProjectiveModel

namespace GaugeDescent

open MvPolynomial AffinePrincipal

theorem orbit_parameter {I : Type} [Fintype I] (x : I → ℂ) {f : (I → ℂ) → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) :
    ∃ (B : ModelObj) (h : B.M.StableOverAlgebraics) (a : B.X) (g : B.X → ℂ),
      (∀ z, B.M.GermAnalytic g z) ∧ g a = f x ∧ ∀ σ, g (h.act σ a) = f (σ ∘ x) := by
  classical
  let e := Fintype.equivFin I
  let p : PrimeChart.Pol (Fintype.card I) := 1
  have hp : p ≠ 0 := one_ne_zero
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro t
    unfold p
    rw [coeff_one]
    split_ifs
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  let B := obj p hp
  let h := stable p ha hp
  let w : region p := ⟨x ∘ e.symm,by simp [region,p]⟩
  let a : B.X := into p w
  let v (z : B.X) := (back p z).val ∘ e
  have he : v a = x := by
    unfold v a
    rw [back_into]
    exact funext fun i => congrArg x (e.symm_apply_apply i)

  have hb (σ : ArithmeticAut) : v (h.act σ a) = σ ∘ x := by
    rw [← he]
    have hh := (h.chart_act σ (nonzero p a)).2
    exact funext fun i => congrFun hh (e i).succ

  have hg (z) : B.M.GermAnalytic (f ∘ v) z := by
    let g : Vec (Fintype.card I+1) → (I → ℂ) := fun u i => u (e i).succ
    have h₀ (t) : AnalyticAt ℂ g t := analyticAt_pi_iff.mpr fun i => (ContinuousLinearMap.proj (e i).succ : Vec (Fintype.card I+1) →L[ℂ] ℂ).analyticAt t
    exact ⟨(0 : Fin (Fintype.card I+1)),nonzero p z,f ∘ g,(hf _).comp (h₀ _),B.M.near_of_forall z fun _ => rfl⟩
  exact ⟨B,h,a,f ∘ v,hg,congrArg f he,fun σ => congrArg f (hb σ)⟩

theorem constant_of_countable_values {I : Type} [Fintype I] (x : I → ℂ) {f : (I → ℂ) → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hc : (range fun σ : ArithmeticAut => f (σ ∘ x)).Countable)
    (σ : ArithmeticAut) : f (σ ∘ x) = f x := by
  obtain ⟨B,h,a,g,hg,he,hb⟩ := orbit_parameter x hf
  letI := B.M.t1
  letI := B.M.locallyCompactSpace_points
  have h' : h.act σ a ∈ B.M.arithmeticClosure {a} := by
    let Y := h.envelope (ZilberPink.point a)
    change h.act σ a ∈ (Y : Set B.X)
    rw [← h.image_eq_of_definedOverAlgebraics (h.envelope_defined (ZilberPink.point a)) σ]
    exact mem_image_of_mem _ (B.M.subset_arithmeticClosure _ (mem_singleton a))
  have hu := h.constant_of_countable_values a hg (by simpa only [hb] using hc) _ h'
  simpa only [hb,he] using hu

end GaugeDescent
end
end ZilberPink.Coordinates
