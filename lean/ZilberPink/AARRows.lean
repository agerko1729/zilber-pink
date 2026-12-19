import ZilberPink.AARGraph

/-!
# Horizontal rows after adjoining the flag coordinates

The appended velocity columns are ignored by the original
connection matrix. Normalize the tangent basis using only
the base projection.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {b k : ℕ} {I : Ultrafilter ℕ} {u : ℕ → ℕ}

def flagRows (A : Matrix (Fin b) (Fin ν) (JetRing ν)) :
    Matrix (Fin b) (Fin (ν+r*r)) (JetRing (ν+r*r)) :=
  fun i => Fin.append (fun j => rename (Fin.castAdd (r*r)) (A i j)) (fun _ => 0)

theorem eval_flagRows (A : Matrix (Fin b) (Fin ν) (JetRing ν)) (z : Vec (ν+r*r)) :
    (flagRows A).map (eval z) = A.map (eval (FrameTuple.base ν r z)) * FrameTuple.baseMatrix ν r := by
  have he (v : Vec (ν+r*r)) : ((flagRows A).map (eval z)).mulVec v =
      (A.map (eval (FrameTuple.base ν r z)) * FrameTuple.baseMatrix ν r).mulVec v := by
    rw [← Matrix.mulVec_mulVec,FrameTuple.mulVec_baseMatrix]
    ext i
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_add]
    simp only [Matrix.map_apply,flagRows,Fin.append_left,Fin.append_right,map_zero,zero_mul,Finset.sum_const_zero,
      add_zero,eval_rename]
    rfl
  ext i j
  have hv := he (Pi.single j 1)
  rw [Matrix.mulVec_single_one,Matrix.mulVec_single_one] at hv
  exact congrFun hv i

theorem low_flagRows {A : Matrix (Fin b) (Fin ν) (JetRing ν)}
    (hu : Tendsto u (I : Filter ℕ) atTop) (ha : LowMatrix I u (fun _ => A)) :
    LowMatrix I u (fun _ => flagRows A) := by
  apply lowMatrix_of_entries hu
  intro i j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · simp only [flagRows,Fin.append_left]
    exact (ha.entry i l).rename (Fin.castAddEmb (r*r))
  simp only [flagRows,Fin.append_right]
  exact lowHeight_zero hu

theorem project_graphBasis {Y : Subvariety X} {y : X} (hy : M.GermAnalytic D.flagGraph y)
    (B : M.ImmersedPlot Y y k) {s : Fin k → Fin n} {W : Matrix (Fin (ν+r*r)) (Fin k) ℂ}
    (h : B.GraphBasis L.j D.flagGraph (flagProjection n r) s W) :
    B.GraphBasis L.j D.graph (FrameTuple.baseMatrix n r) s (FrameTuple.baseMatrix ν r * W) := by
  let R := FrameTuple.baseMatrix ν r
  have he : FrameTuple.baseMatrix n r * (R * W) = flagProjection n r * W := (Matrix.mul_assoc _ _ _).symm
  refine ⟨by rw [he,h.one],by rw [he]; exact h.bound,fun l => ?_⟩
  obtain ⟨t,h₁,h₂⟩ := h.lifts l
  refine ⟨t,?_,by rw [he,h₂]⟩
  let π := R.mulVecLin.toContinuousLinearMap
  have hp : π ∘ (D.flagGraph ∘ B.g) = D.graph ∘ B.g := by
    funext v
    change (FrameTuple.baseMatrix ν r).mulVec (D.extendFrame (D.graph (B.g v))) = _
    rw [FrameTuple.mulVec_baseMatrix,base_extendFrame]
    rfl
  change π (W.col l) = _
  rw [h₁,← hp,fderiv_comp _ π.differentiableAt ((B.center.symm ▸ hy).plot B.plot).differentiableAt,
    π.fderiv,ContinuousLinearMap.comp_apply]

variable {g h : ℝ} {y₀ : ℕ → X} {Z : ℕ → Subvariety X}

theorem exists_flag_samples (hs : M.Smooth) (hu : 0 ≤ h ∧ Tendsto u (I : Filter ℕ) atTop)
    (hg : h < g) (hc : ((5*(2+(ν+r*r)) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ y₀) (I : Filter ℕ) (𝓝 (M.point x)))
    (hb : M.BaseSamples I u h L.j Z y₀) (hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (Z a)).toNat = k) :
    ∃ (y : ℕ → X) (W : ℕ → Matrix (Fin (ν+r*r)) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin n) ℂ)
      (A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν)),
      Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      M.BaseSamples I u g L.j Z y ∧ Samples I u g (D.flagGraph ∘ y) W ∧
      LowMatrix I u (fun _ => flagRows A) ∧ D.KernelRows A ∧
      ∀ᶠ a in (I : Filter ℕ), systemAt (fun _ => flagRows A) (D.flagGraph ∘ y) a * W a = 0 ∧
        Q * (flagProjection n r * W a) = 1 ∧ Nonempty (M.ImmersedPlot (Z a) (y a) k) := by
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hp (y : X) : (flagProjection n r).mulVec (D.flagGraph y) = M.chart L.j y := by
    rw [mulVec_flagProjection,flagGraph_coords]
  obtain ⟨y,s,W,hy,_,hW,hb',hw⟩ := ProjectiveModel.exists_samples_near hs hu hg hc ht hj D.flagGraph_analytic
    (M.near_of_forall x hp) (hb.mem.mono fun _ h => h.1) hd
  obtain ⟨A,hA,h⟩ := D.exists_low_horizontal
  have hker : D.KernelRows A := h.mono fun _ h w hw hm h' hq s p C =>
    h.2 w hw hm h' hq s p C (FrameTuple.baseMatrix n r) (FrameTuple.mulVec_baseMatrix n r)
  let Q := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix s id
  refine ⟨y,W,Q,A,hy,hb' hb,hW,low_flagRows hu.2 (hA _ _ hu.2),hker,?_⟩
  have hv := D.graph_horizontal (h.mono fun _ h => h.1)
  filter_upwards [hw,hv.eventually_of_tendsto hy,D.flagGraph_analytic.near.eventually_of_tendsto hy] with a hw hv hf
  obtain ⟨B,hB⟩ := hw.2.2
  refine ⟨?_,?_,⟨B⟩⟩
  · change (flagRows A).map (eval (D.extendFrame (D.graph (y a)))) * W a = 0
    rw [eval_flagRows,base_extendFrame,Matrix.mul_assoc]
    exact hv k _ B s _ (D.project_graphBasis hf B hB)
  change ((1 : Matrix (Fin n) (Fin n) ℂ) * (flagProjection n r * W a)).submatrix s id = 1
  rw [Matrix.one_mul,hB.one]

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
