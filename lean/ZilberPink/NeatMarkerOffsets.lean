import ZilberPink.NeatMarkerSeed
import ZilberPink.NeatMarkerSelect

/-! Simultaneous choice of distinct offsets for the elliptic parameters. -/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates Function Set
noncomputable section
variable {ι : Type} [Fintype ι]

private theorem offsets_list (P : Seed) (hp : P.H.det ≠ 0) (s : ι → ℂ) (L : List ι) (hn : L.Nodup) :
    ∃ v : ι → ℂ, (∀ i ∈ L, ∀ j ∈ L, v i = v j → i = j) ∧
      (∀ i ∈ L, lam (s i + v i) ≠ 0 ∧ lam (s i + v i) ≠ 1) ∧ Good (L.map (fun i => s i + v i)) P := by
  classical
  induction L with
  | nil => exact ⟨0, by simp, by simp, True.intro⟩
  | cons i L ih =>
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    obtain ⟨v,hv,hg,hGood⟩ := ih hL
    let R := L.map fun i => s i + v i
    have hR : (expand R P).H.det ≠ 0 := by
      apply expand_basis R P hp
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact hg j hj
    obtain ⟨t,ht,h₀,h₁,haxis⟩ := exists_freeAxis (expand R P).a hR (finite_range fun j => s i + v j).countable
    let v' := update v i (t - s i)
    have he : s i + v' i = t := by simp [v']
    have he' (j : ι) (hj : j ∈ L) : v' j = v j :=
      update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    have hnew (j : ι) (hj : j ∈ L) : v' i ≠ v' j := by
      intro h
      rw [h,he' j hj] at he
      exact ht ⟨j,he⟩
    have hmap : L.map (fun j => s j + v' j) = R :=
      List.map_congr_left fun j hj => congrArg (s j + ·) (he' j hj)
    refine ⟨v',?_,?_,?_⟩
    · intro u hu w hw h
      rcases List.mem_cons.mp hu with hu' | hu' <;> rcases List.mem_cons.mp hw with hw' | hw'
      · exact hu'.trans hw'.symm
      · exact (hnew _ hw' (hu' ▸ h)).elim
      · exact (hnew _ hu' (hw' ▸ h.symm)).elim
      exact hv u hu' w hw' (by rwa [he' u hu',he' w hw'] at h)
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [he]
        exact ⟨h₀,h₁⟩
      rw [he' j hj]
      exact hg j hj
    rw [List.map_cons,he,hmap]
    exact ⟨hGood,haxis⟩

theorem exists_offsets {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (W : WeightedVariation M 1) (x : X) (s : ι → ℂ) :
    ∃ v : ι → ℂ, Injective v ∧ (∀ i, lam (s i + v i) ≠ 0 ∧ lam (s i + v i) ≠ 1) ∧
      Good (Finset.univ.toList.map (fun i => s i + v i)) (seed W x) := by
  obtain ⟨v,hv,ha,hg⟩ := offsets_list (seed W x) (W.V.polarized x x (W.V.covers x)).basis s
    Finset.univ.toList (Finset.nodup_toList _)
  exact ⟨v,fun i j h => hv i (by simp) j (by simp) h,fun i => ha i (by simp),hg⟩

end
end ZilberPink.Legendre.NeatMarker
