import ZilberPink.ImageDirection

/-!
# Isolating a central value by projection to the rank bound

The linear map can be chosen simultaneously injective on
a countable collection of subspaces of dimension at most
the rank bound. Isolation here is local on the source.
-/

namespace ZilberPink.Coordinates.AnalyticImageMap

open Filter Set Module Function
open scoped Topology

variable {n k m : ℕ} (F : AnalyticImageMap n k) (π : Vec n →L[ℂ] Vec m)

theorem range_projection {t : Vec F.d} (ht : t ∈ F.U) :
    (fderiv ℂ (π ∘ F.f) t).toLinearMap.range =
      (fderiv ℂ F.f t).toLinearMap.range.map π.toLinearMap := by
  rw [(π.hasFDerivAt.comp t (F.analytic t ht).differentiableAt.hasFDerivAt).fderiv]
  ext y
  exact ⟨fun ⟨u, hu⟩ => ⟨_, ⟨u, rfl⟩, hu⟩, fun ⟨_, ⟨u, rfl⟩, hu⟩ => ⟨u, hu⟩⟩

noncomputable def project : AnalyticImageMap m k where
  d := F.d
  f := π ∘ F.f
  U := F.U
  isOpen := F.isOpen
  analytic t ht := (π.analyticAt _).comp (F.analytic t ht)
  rank_le t ht := by
    rw [F.range_projection π ht]
    exact (Submodule.finrank_map_le _ _).trans (F.rank_le t ht)

theorem Isolates.comp {F : AnalyticImageMap n k} {π : Vec n →L[ℂ] Vec m} {x : Vec n}
    {l : ℕ} {ρ : Vec m →L[ℂ] Vec l} (h : F.Isolates π x) (h' : (F.project π).Isolates ρ (π x)) :
    F.Isolates (ρ.comp π) x := by
  intro t ht he
  have hh := h' t ht (congrArg π he)
  filter_upwards [h t ht he, hh] with u hu hu' hm
  exact hu (hu' hm)

theorem exists_projection {ι : Type*} [Countable ι] (F : ι → AnalyticImageMap n k)
    (h : k ≤ n) (x : Vec n) (T : Set (Submodule ℂ (Vec n))) (ht : T.Countable)
    (hd : ∀ B ∈ T, finrank ℂ B ≤ k) :
    ∃ π : Vec n →L[ℂ] Vec k, (∀ B ∈ T, InjOn π (B : Set _)) ∧ ∀ i, (F i).Isolates π x := by
  induction n, h using Nat.le_induction with
  | base =>
    exact ⟨ContinuousLinearMap.id ℂ _, fun _ _ => injective_id.injOn,
      fun _ _ _ _ => Eventually.of_forall fun _ h => h⟩
  | succ n hn ih =>
    obtain ⟨π, hπ, hF⟩ := exists_projection_step F hn x T ht hd
    let S := (fun B : Submodule ℂ (Vec (n + 1)) => B.map π.toLinearMap) '' T
    have hs : ∀ B ∈ S, finrank ℂ B ≤ k := by
      rintro _ ⟨B, hB, rfl⟩
      exact (Submodule.finrank_map_le _ _).trans (hd B hB)
    obtain ⟨ρ, hρ, hG⟩ := ih (fun i => (F i).project π) (π x) S (ht.image _) hs
    refine ⟨ρ.comp π, ?_, fun i => (hF i).comp (hG i)⟩
    intro B hB y hy z hz he
    exact hπ B hB hy hz (hρ _ ⟨B, hB, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ he)

end ZilberPink.Coordinates.AnalyticImageMap
