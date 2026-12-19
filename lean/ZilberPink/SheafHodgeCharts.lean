import ZilberPink.SheafHodgeData

/-!
# Coordinate variation associated to a marked lattice sheaf
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}

namespace SheafVariation

variable (D : SheafVariation M r) {i j k x : X}

theorem id_change (hi : x ∈ D.patch i) : D.change i i x = 1 := D.frames.id_change hi

theorem cocycle (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) (hk : x ∈ D.patch k) :
    D.change i j x * D.change j k x = D.change i k x := D.frames.cocycle hi hj hk

def transition (hi : x ∈ D.patch i) (hj : x ∈ D.patch j) : RationalChange r where
  l := (D.change i j x).map (Int.castRingHom ℂ)
  v := (D.change j i x).map (Int.castRingHom ℂ)
  lv := by rw [← Matrix.map_mul,D.cocycle hi hj hi,D.id_change hi]; simp
  vl := by rw [← Matrix.map_mul,D.cocycle hj hi hj,D.id_change hj]; simp
  l_rat u v := ⟨D.change i j x u v,by simp⟩
  v_rat u v := ⟨D.change j i x u v,by simp⟩

theorem preferred {d : ℕ} {f : Vec d → X} (hf : M.Plot f) :
    ∃ B, HorizontalFrame D.label (D.H (f 0) ∘ f) B := by
  obtain ⟨k,P,h⟩ := D.sections (f 0)
  have hx : P.g 0 ∈ D.patch (f 0) := P.center.symm ▸ D.frames.covers (M.point (f 0))
  have hu := P.plot.eventually_of_near (D.openPatch hx)
  obtain ⟨B,hb⟩ := (horizontalFrame_iff_sections (hu.mono fun _ hy => (D.polarized _ _ hy).basis)).mpr h
  obtain ⟨_,ha,he⟩ := P.factor hf (Eventually.of_forall fun _ => mem_univ _)
  let p := P.q ∘ M.chart P.j ∘ f
  have hp : AnalyticAt ℂ p 0 := P.analytic.comp_of_eq ha rfl
  exact ⟨_,hb.of_factorization hp P.origin (he.mono fun _ h' => congrArg (D.H (f 0)) h')⟩

end SheafVariation
end
end ZilberPink.Coordinates
