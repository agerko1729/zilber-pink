import ZilberPink.RealCMEven
import ZilberPink.TriangleCuspInvariants

/-!
# Finiteness at source defect at most one in every modular power

No restriction on the number of elliptic factors is needed here.
Any proper optimum must be covered by the Zariski closure of the
simultaneous CM points. If there are finitely many of the latter,
the proper optima are points.
-/

namespace ZilberPink.Legendre

open Set Coordinates ModelObj AffineLine
noncomputable section

namespace Factors

variable {I : Type} [Finite I] {S : ModelObj} {W : WeightedVariation S.M 1}
    {f : I → S.X → Space twice} (P : Parameters W (values f))
    (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (values f)) {Y : Subvariety S.X}
include P hf hi

theorem Parameters.optima_of_small_defect
    (hd : W.V.data.e Y ≤ 1) (hc : {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional}.Finite) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  letI := S.M.t1
  let g := fun _ : S.X => Classical.arbitrary origin.X
  have hg : S.M.RegularInCharts origin.M g := S.M.regular_const _ _
  have hu : Function.Injective (fun x => (g x,values f x)) := fun _ _ h => hi (Prod.mk.inj h).2
  refine ((hc.image (fun x => ZilberPink.point x)).insert Y).subset fun Z hz => ?_
  by_cases hn : Z = Y
  · exact Or.inl hn
  have he := (hz.2 Y Subset.rfl (lt_of_le_of_ne (show Z ≤ Y from hz.1) hn)).trans_le hd
  have hl := P.dimension_le hg hf hu Z
  have ht : sdim Z = sdim (whole origin.X) + W.V.data.a Z := by
    rw [Variation.source_defect_sdim] at he
    rw [origin_dimension] at hl ⊢
    omega
  have hb := P.dense_CM_of_dimension hg hf hu ht
  obtain ⟨x,hx,hg⟩ := (W.V.domain_isGreatest Z).1
  have hm : x ∈ {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional} := by
    rw [←hb] at hx
    refine closure_minimal ?_ hc.isClosed hx
    exact fun _ h => ⟨hz.1 h.1,h.2⟩
  refine Or.inr ⟨x,hm,?_⟩
  by_contra h
  have hp := sdim_strictMono S.smooth.1 (lt_of_le_of_ne (show ZilberPink.point x ≤ Z from singleton_subset_iff.mpr hx) h)
  have he := (P.point_zero_iff x).mpr hm.2
  rw [S.point_dim,ht,origin_dimension] at hp
  omega

end Factors

namespace RealCM

open TriangleCusp Factors
variable {k : ℕ} {Y : Subvariety (power k).X}

theorem finite_optima {A : Set (Vec k)} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ A)
    (hf : (simultaneous A).Finite) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  apply (standardParameters.power origin line k).optima_of_small_defect
    (external_regular origin line k regular_axis_gain) (values_ordinary_injective k) hd
  have he : Function.Injective (values (origin.slot line k)) := by
    intro x y h
    exact origin.power_ext line (Subsingleton.elim ..) (fun j => coord_injective (congrFun h j))
  exact (hf.preimage he.injOn).subset (fun x hx => ⟨fun j => hx.2 (j,0),hi x hx.1⟩)

theorem finite_optima_of_no_real_direction {A : Set (Vec k)} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ A)
    (h : ¬ HasRealDirection (conjugates A)) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  finite_optima hd hi (finite_of_no_real_direction h)

theorem finite_optima_even_sum {n : ℕ} (hn : 0 < n) (c : ℂ) (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), evenSum n (js (origin.slot line k) x) = c) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  finite_optima (A:={v | evenSum n v = c}) hd hi (finite_even_sum k n hn c)

theorem defect_hypersurface (hd : (k:ℤ) ≤ sdim Y + 1) : (joint k).V.data.e Y ≤ 1 := by
  have h : (joint k).V.data.a Y ≤ k :=
    ((joint k).V.domain_mono (le_whole Y)).trans_eq (standard_power_domain origin k)
  rw [Variation.source_defect_sdim]
  omega

end RealCM
end
end ZilberPink.Legendre
