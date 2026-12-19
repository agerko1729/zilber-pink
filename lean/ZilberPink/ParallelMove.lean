import ZilberPink.ParallelSpace
import ZilberPink.BandRegionMove

/-!
# Reaching admissible offsets within arbitrary open regions
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)

open Metric MvPolynomial

theorem continuous_position : Continuous (F.position A) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases
  · exact A.param.continuous_eval.comp (continuous_subtype_val.comp F.cover.continuous)
  have hc : Continuous (fun u : F.region => M.chart F.j (M.value u.val)) := continuous_iff_continuousAt.mpr
    fun u => (M.continuousAt_chart (F.coord_ne _ u.property)).comp_of_eq continuous_subtype_val.continuousAt rfl
  rename_i k
  exact (continuous_apply k).comp hc

theorem joined_offset {U : Set (Vec (n+1))} (hu : IsOpen U) {z : Vec (n+1)} (hz : z ∈ range (F.position A) ∩ U)
    {p : Pol d} (hp : p ≠ 0) :
    ∃ v, JoinedIn (range (F.position A) ∩ U) z v ∧ eval (F.offsetMap A v) p ≠ 0 := by
  obtain ⟨w,hw⟩ := hz.1
  let T := PolynomialOpen.tilt A.v A.ne
  let f := T.symm ∘ Subtype.val ∘ F.proj
  have hd : IsOpen {t : Vec (d+1) | eval t F.p ≠ 0} := isOpen_ne_fun F.p.continuous_eval continuous_const
  have h : IsLocalHomeomorph f := T.symm.isLocalHomeomorph.comp
    (hd.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp F.cover.isLocalHomeomorph)
  obtain ⟨e,he,hf⟩ := h w
  let g := F.position A ∘ e.symm
  have h₀ : g (e w) = z := by simp only [g,comp_apply,e.left_inv he,hw]
  have hc := F.continuous_position A
  have ht := e.map_source he
  have ho : e.target ∩ g ⁻¹' U ∈ 𝓝 (e w) := inter_mem (e.open_target.mem_nhds ht)
    ((hc.continuousAt.comp (e.symm.continuousAt ht)).preimage_mem_nhds (hu.mem_nhds (show g (e w) ∈ U from h₀.symm ▸ hz.2)))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ho
  let j : Vec d → Vec (d+1) := fun v => Fin.cons (e w 0) v
  have hj : Continuous j := by
    apply continuous_pi
    intro i
    cases i using Fin.cases
    · exact continuous_const
    · exact continuous_apply _
  have heq : j (Fin.tail (e w)) = e w := Fin.cons_self_tail _
  have ht : ∀ᶠ v in 𝓝 (Fin.tail (e w)), j v ∈ ball (e w) r :=
    (heq ▸ hj.tendsto (Fin.tail (e w))).eventually (ball_mem_nhds _ hr)
  obtain ⟨v,hn,hv⟩ := ((frequently_eval_ne hp _).and_eventually ht).exists
  have hi := ((convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr⟩).joinedIn _ (mem_ball_self hr) _ hv
  have hmap : MapsTo g (ball (e w) r) (range (F.position A) ∩ U) := fun t h => ⟨mem_range_self _,(hsub h).2⟩
  have hh := (hi.map_continuousOn (hc.comp_continuousOn (e.symm.continuousOn.mono (fun _ h => (hsub h).1)))).mono hmap.image_subset
  change JoinedIn _ (g (e w)) (g (j v)) at hh
  refine ⟨g (j v),h₀ ▸ hh,?_⟩
  rw [show F.offsetMap A (g (j v)) = Fin.tail (f (e.symm (j v))) from F.offset_position A _,hf,e.right_inv (hsub hv).1]
  exact hn

end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
