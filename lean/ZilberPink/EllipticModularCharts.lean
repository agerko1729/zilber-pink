import ZilberPink.EllipticModularColumns
import ZilberPink.EllipticModularOrient

/-!
# Half-plane charts for an arbitrary integral elliptic variation

The splitting need not depend holomorphically on the base.
The horizontal filtration frame gives analyticity of its slope.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

def Variation.IsElliptic (V : Variation M 2) : Prop :=
  V.weight = 1 ∧ ∃ s : Equiv.Perm (Fin 2), V.label ∘ s = UpperCharts.label

namespace UpperCharts

open ColumnOrder

variable (W : Variation M 2) (hw : W.weight = 1) (s : Equiv.Perm (Fin 2)) (hs : W.label ∘ s = label)
  {Q : Matrix (Fin 2) (Fin 2) ℚ} (hq : ∀ i, W.Q i = Q) (hp : PositiveForm Q)

include hw hs hq hp in
theorem oriented_frame {i x : X} (hi : x ∈ W.patch i) :
    Polarized 1 label form (reorder s (W.H i x)) := by
  have h := W.polarized i x hi
  rw [hw,hq] at h
  exact ColumnOrder.polarized s _ hs (hp.polarized h)

include hq hp in
private theorem determinant {i j x : X} (hi : x ∈ W.patch i) (hj : x ∈ W.patch j) :
    (W.change i j x).det = 1 := by
  obtain ⟨c,hc,he⟩ := hp
  let e := W.transition hi hj
  have h : e ∈ Legendre.Modular.level := by
    refine ⟨W.transition_integral hi hj,fun u v => ?_⟩
    have ht : pairing (W.Q i) (e.l.mulVec u) (e.l.mulVec v) = pairing (W.Q j) u v :=
      W.isometry i j x hi hj u v
    rw [hq,hq,he,he] at ht
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') ht
  obtain ⟨g,hg⟩ := (Legendre.Modular.mem_level_iff e).mp h
  have ht : W.change i j x = g.val := Matrix.ext fun u v =>
    Int.cast_injective (α := ℂ) (congrArg (fun t : RationalChange 2 => t.l u v) hg)
  rw [ht,g.property]

def fromOriented : UpperCharts M where
  patch := W.patch
  covers := W.covers
  openPatch := W.openPatch
  change := W.change
  id_change := W.id_change
  cocycle := W.cocycle
  locallyConstant := W.locallyConstant
  det _ _ _ hi hj := determinant W hq hp hi hj
  value i x := slope (reorder s (W.H i x))
  pos _ _ hi := (upper_column (oriented_frame W hw s hs hq hp hi).mem_polarizedFrames).2
  analytic i d f hf hi := by
    have ht := hf.eventually_of_near (W.openPatch i _ hi)
    obtain ⟨B,hB⟩ := W.transversality i d f hf ht
    have he : ∀ᶠ t in 𝓝 0, reorder s (B t) ∈ Flags ∧
        slope (reorder s (B t)) = slope (reorder s (W.H i (f t))) := by
      filter_upwards [ht,hB.flags] with t ht hb
      have h := oriented_frame W hw s hs hq hp ht
      have hu (p : ℤ) : step label (reorder s (B t)) p = step label (reorder s (W.H i (f t))) p := by
        rw [steps s _ hs,steps s _ hs]
        exact hb.2 p
      have ha : reorder s (B t) ∈ Flags := ⟨det_ne_zero s _ hb.1,_,h,hu⟩
      exact ⟨ha,(steps_iff_slope ha h.mem_polarizedFrames).mp hu⟩
    have hn := (upper_column he.self_of_nhds.1).1
    exact ((hB.analytic 0 (s 0)).div (hB.analytic 1 (s 0)) hn).congr (he.mono fun _ h => h.2)
  mobius i j x hi hj := by
    let F := fun k => reorder s (W.H k x)
    let u := fun k => slope (F k)
    have hl (k : X) (hk : x ∈ W.patch k) (v : Vec 2) :
        v ∈ step W.label (W.H k x) 1 ↔ v 0 = u k * v 1 := by
      rw [← steps s _ hs]
      have h := oriented_frame W hw s hs hq hp hk
      exact step_one_frame h.basis (div_mul_cancel₀ _ (upper_column h.mem_polarizedFrames).1).symm v
    let v : Vec 2 := ![u j,1]
    have hv := (hl j hj v).mpr (by simp [v])
    have hv' := (hl i hi _).mp ((W.transition_step hi hj 1).subset ⟨v,hv,rfl⟩)
    change (W.change i j x 0 0 : ℂ) * u j + W.change i j x 0 1 =
      u i * ((W.change i j x 1 0 : ℂ) * u j + W.change i j x 1 1)
    simpa [Variation.transition,Matrix.mulVec,dotProduct,Fin.sum_univ_two,v] using hv'

theorem fromOriented_pieces {i x : X} (hi : x ∈ W.patch i) (p : ℤ) :
    piece W.label (W.H i x) p = piece label (splitting ((fromOriented W hw s hs hq hp).value i x)) p := by
  let U := fromOriented W hw s hs hq hp
  have h := oriented_frame W hw s hs hq hp hi
  have h' := UpperCharts.polarized (U.pos i x hi)
  rw [← pieces s _ hs]
  apply h.piece_eq_of_step_eq h'
  apply (steps_iff_slope h.mem_polarizedFrames h'.mem_polarizedFrames).mpr
  rw [splitting,slope_frame]
  rfl

end UpperCharts

end
end ZilberPink.Coordinates
