import ZilberPink.YPMonodromy
import ZilberPink.ACBFlat

/-!
# Parallel transport on a simply connected parameter space

A continuous symmetry fixing the map to the base acts
on the parallel marking by one fixed loop transport.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    (F : C(Y,M.Points)) (y : Y)

theorem transportChange_eq_of_same {a b c d : M.Points} (γ : Path a b) (δ : Path c d)
    (h : ∀ t, γ t = δ t) : V.transportChange γ = V.transportChange δ := by
  have hac : a = c := by simpa using h 0
  have hbd : b = d := by simpa using h 1
  subst c d
  rw [show γ = δ from Path.ext (funext h)]

noncomputable def parallelMark (u : Y) : RationalChange r :=
  V.transportChange ((PathConnectedSpace.somePath u y).map F.continuous)

theorem parallelMark_path {u : Y} (γ : Path u y) :
    V.parallelMark F y u = V.transportChange (γ.map F.continuous) :=
  V.transportChange_homotopic ((SimplyConnectedSpace.paths_homotopic _ γ).map F)

theorem parallelMark_trans {u v : Y} (γ : Path u v) :
    V.parallelMark F y u = V.parallelMark F y v * V.transportChange (γ.map F.continuous) := by
  let δ := PathConnectedSpace.somePath v y
  rw [V.parallelMark_path F y (γ.trans δ),Path.map_trans,V.transportChange_trans_mul]
  rfl

theorem parallelMark_symmetry (S : C(Y,Y)) (hs : ∀ t, F (S t) = F t) (u : Y) :
    V.parallelMark F y (S u) = V.parallelMark F y (S y) * V.parallelMark F y u := by
  let γ := PathConnectedSpace.somePath u y
  rw [V.parallelMark_trans F y (γ.map S.continuous),V.parallelMark_path F y γ]
  exact congrArg (V.parallelMark F y (S y) * ·) (V.transportChange_eq_of_same _ _ fun t => hs (γ t))

theorem parallelMark_near [LocPathConnectedSpace Y] (u : Y) :
    ∀ᶠ v in 𝓝 u, ∃ h : M.value (F v) ∈ V.patch (M.value (F u)),
      V.parallelMark F y v = V.parallelMark F y u * V.transition h (V.covers (M.value (F v))) := by
  let x := M.value (F u)
  let W := F ⁻¹' (M.value ⁻¹' V.patch x)
  have hw : W ∈ 𝓝 u := F.continuous.continuousAt ((V.isOpen_latticePatch x).mem_nhds (V.covers x))
  filter_upwards [pathComponentIn_mem_nhds hw] with v hv
  obtain ⟨γ,hγ⟩ := (show JoinedIn W u v from hv).symm
  have hi : M.value (F v) ∈ V.patch x := by simpa [W] using hγ 0
  let δ := γ.map F.continuous
  have he : V.transportChange δ = V.transition hi (V.covers (M.value (F v))) := by
    rw [V.transportChange_in δ hγ hi (V.covers x)]
    change V.transition (V.covers x) (V.covers x) * _ = _
    rw [V.transition_self,one_mul]
  exact ⟨hi,(V.parallelMark_trans F y γ).trans (congrArg _ he)⟩

end ZilberPink.Coordinates.Variation
