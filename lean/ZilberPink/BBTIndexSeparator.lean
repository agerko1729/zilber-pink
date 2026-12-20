import ZilberPink.BBTIndexGrowth

/-!
# Separating ordinary sheets with continuous global functions
-/

namespace ZilberPink.RiemannCover.LineProjection
open PathCover Set Filter Function Polynomial Topology
open scoped Classical
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] (B : LineProjection Ω)

def cuts := ∏ c ∈ B.P, (X - C c)

theorem cuts_ne (x : Ω) : B.cuts.eval (B.j x) ≠ 0 ↔ x ∈ B.good := by
  simp [cuts,eval_prod,Finset.prod_ne_zero_iff,sub_ne_zero,good,punctured]

def extend (f : B.good → ℂ) (x : Ω) :=
  if h : x ∈ B.good then B.cuts.eval (B.j x) * f ⟨x,h⟩ else 0

theorem extend_val (f : B.good → ℂ) (x : B.good) :
    B.extend f x.val = B.cuts.eval (B.j x.val) * f x := dif_pos x.property

variable [T2Space Ω] {f : B.good → ℂ}

theorem controlled_extend (h : B.sheets.Controlled f) : B.Controlled (B.extend f) := by
  have he (x : Ω) (hx : x ∈ B.good) : B.Germ (B.extend f) x := by
    let y : B.good := ⟨x,hx⟩
    obtain ⟨g,hg,he⟩ := h.germ y
    refine ⟨fun t => B.cuts.eval t * g t, ?_,?_⟩
    · exact (analyticAt_id.aeval_polynomial B.cuts).mul hg
    rw [show 𝓝 x = map Subtype.val (𝓝 y) from (B.open_good.isOpenEmbedding_subtypeVal.map_nhds_eq y).symm]
    apply eventually_map.mpr
    filter_upwards [he] with u hu
    rw [B.extend_val,hu]
    rfl
  have hg := ((Grows.coord (Sheets.z (π := B.π))).eval B.cuts).mul h.growth
  obtain ⟨C,N,hC,hg⟩ := hg
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_,he,⟨C,N,hC,fun x => ?_⟩⟩
  · by_cases hx : x ∈ B.good
    · exact (he _ hx).continuousAt
    have hn : B.cuts.eval (B.j x) = 0 := not_ne_iff.mp (mt (B.cuts_ne x).mp hx)
    obtain ⟨K,p,hK,hp⟩ := h.growth
    have hh : Continuous (fun u => ‖B.cuts.eval (B.j u)‖ * (K * (1 + ‖B.j u‖)^p)) :=
      (B.cuts.continuous.comp B.proper.continuous).norm.mul
        (continuous_const.mul ((continuous_const.add B.proper.continuous.norm).pow _))
    rw [ContinuousAt,show B.extend f x = 0 from dif_neg hx,tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ (show Tendsto _ (𝓝 x) (𝓝 0) by simpa [hn] using hh.tendsto x)
    intro u
    by_cases hu : u ∈ B.good
    · rw [extend,dif_pos hu,norm_mul]
      exact mul_le_mul_of_nonneg_left (hp ⟨u,hu⟩) (norm_nonneg _)
    rw [extend,dif_neg hu,norm_zero]
    positivity
  by_cases hx : x ∈ B.good
  · rw [extend,dif_pos hx]
    exact hg ⟨x,hx⟩
  rw [extend,dif_neg hx,norm_zero]
  positivity

theorem exists_separators :
    ∃ (n : ℕ) (F : Fin n → Ω → ℂ), (∀ i, B.Controlled (F i)) ∧
      ∀ t : punctured B.P, ∃ i, Injective ((F i) ∘ Subtype.val ∘ B.sheets.list t) := by
  obtain ⟨n,F,hF⟩ := B.sheets.exists_distinct_coordinates B.sheets.separators
  refine ⟨n,fun i => B.extend (fun y => F.v y i),fun i => B.controlled_extend (F.controlled i),fun t => ?_⟩
  obtain ⟨i,hi⟩ := hF t
  refine ⟨i,fun k l h => hi ?_⟩
  have hh (j) : B.j (B.sheets.list t j).val = t.val := congrArg Subtype.val (B.sheets.list_proj t j)
  simp only [comp_apply,B.extend_val,hh] at h
  have hn := (B.cuts_ne _).mpr (B.sheets.list t k).property
  rw [hh] at hn
  exact mul_left_cancel₀ hn h

end
end ZilberPink.RiemannCover.LineProjection
