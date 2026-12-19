import ZilberPink.MixedImageUltra

/-!
# Refining the chart above a limit point
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch

variable (P : ImagePatch n) {F : Ultrafilter (Vec n)}

theorem lift (hF : (F : Filter _) ≤ 𝓝 x) (h : P.core ∈ F) :
    ∃ t ∈ P.F.U, P.F.f t = x ∧ (F : Filter _) ≤ Filter.map P.F.f (𝓝 t) := by
  let H := Ultrafilter.ofComapInfPrincipal (show P.F.f '' P.K ∈ F from h)
  have he : H.map P.F.f = F := Ultrafilter.ofComapInfPrincipal_eq_of_map h
  have hk : P.K ∈ H := Ultrafilter.ofComapInfPrincipal_mem h
  obtain ⟨t,ht,hh⟩ := P.compact.ultrafilter_le_nhds H (le_principal_iff.mpr hk)
  have hm : (F : Filter _) ≤ Filter.map P.F.f (𝓝 t) := by rw [← he]; exact map_mono hh
  exact ⟨t,P.subset ht,tendsto_nhds_unique (show Tendsto id (F : Filter _) _ from
    (hm.trans (P.F.analytic t (P.subset ht)).continuousAt)) hF,hm⟩

theorem refine_at {t : Vec P.F.d} (ht : t ∈ P.F.U)
    (hF : (F : Filter _) ≤ Filter.map P.F.f (𝓝 t)) (hs : ∀ᶠ u in 𝓝 t, P.F.f u ∈ S) :
    ∃ Q : ImagePatch n, Q.rank = P.rank ∧ Q.region ⊆ S ∧ Q.core ∈ F := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp ((P.F.isOpen.eventually_mem ht).and hs)
  let Q := P.restrict (Metric.ball t r) (Metric.closedBall t (r/2)) Metric.isOpen_ball
    (fun _ h => (hu h).1) (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (half_lt_self hr))
  refine ⟨Q,rfl,?_,hF (image_mem_map (Metric.closedBall_mem_nhds t (half_pos hr)))⟩
  rintro _ ⟨y,hy,rfl⟩
  exact (hu hy).2

end ImagePatch
end
end ZilberPink.Coordinates
