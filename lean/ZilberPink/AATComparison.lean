import ZilberPink.AATHeight
import ZilberPink.AATMetric

/-!
# Local comparison of intrinsic and marked heights

All subvarieties and all integral isometric copies of their generic
groups use the same constant near a fixed point in a fixed marking.
The copy need only contain the marked point group there.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {i x : X}

theorem near_basisHeight_of_lengthBound (hs : M.Smooth) (hi : x ∈ V.patch i) :
    ∃ C : ℕ, M.Near x (fun y => ∀ B, Polarized V.weight V.label (V.Q i) B →
      V.markedGroup i y ⊆ pointGroup V.weight V.label B → ∀ H, LengthBound V.weight V.label (V.Q i) B H →
        pointBasisHeight V.weight V.label B ≤ C * H) := by
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  choose c hc hb using fun j => V.near_pair_bound hs hi t.1 j
  let T := Finset.range (t.2 + 1)
  let C := T.sup c
  have hle (j) (hj : j ≤ t.2) : c j ≤ C := Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hC := (hc 0).trans (hle 0 (Nat.zero_le _))
  obtain ⟨A⟩ := hs.2.exists_local_plot x
  have hb' (j) := A.plot.eventually_of_near (A.center.symm ▸ hb j)
  refine ⟨C,A.near_of_eventually ?_⟩
  filter_upwards [(eventually_all_finset T).mpr (fun j _ => hb' j),
    A.plot.eventually_of_near (A.center.symm ▸ V.openPatch i x hi)] with z h hy B hB hg H hH
  apply basisHeight_le
  refine ⟨hH.1.trans (le_mul_of_one_le_left' hC),fun j hj p => ?_⟩
  obtain ⟨k,b,hind,hv,he,hspan⟩ := hH.2 j hj p
  refine ⟨k,b,hind,hv,fun l s => ?_,hspan⟩
  have hh := hodgeVectors_antitone (V.polarized i _ hy) hB hg t.1 j p (hv l)
  have hn := h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (b l) hh.1 hh.2.1 H (he l)
  exact (norm_le_pi_norm _ _).trans (hn.trans (Nat.cast_le.mpr (Nat.mul_le_mul_right H (hle j hj))))

theorem near_intrinsicHeight (hs : M.Smooth) (hi : x ∈ V.patch i) :
    ∃ C : ℕ, M.Near x (fun y => ∀ (Z : Subvariety X) (v : X), v ∈ (Z : Set X) →
      V.dimPointLie v = V.data.g Z → ∀ e : RationalChange r, e.integral →
      (∀ s t, pairing (V.Q i) (e.l.mulVec s) (e.l.mulVec t) = pairing (V.Q v) s t) →
      V.markedGroup i y ⊆ e.act '' V.markedGroup v v →
      let b := pointBasisHeight V.weight V.label (e.l * V.H v v)
      b ≤ C * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b) := by
  obtain ⟨c,hc⟩ := V.near_basisHeight_of_lengthBound hs hi
  obtain ⟨d,_,hd⟩ := lengthBound_of_pointBasisHeight V.weight V.label (V.Q i)
  refine ⟨max c d,hc.mono ?_⟩
  intro y hy Z v hv hm e he hp hg
  have hB := (V.polarized v v (V.covers v)).of_rational_isometry (V.polarized i x hi) e hp
  have heq : e.act '' V.markedGroup v v = pointGroup V.weight V.label (e.l * V.H v v) :=
    e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
  rw [heq] at hg
  have hh := V.intrinsicBound_transport_iff hs hv hm e he hp
  exact ⟨(hy _ hB hg _ ((hh _).mp (V.intrinsicHeight_spec Z))).trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    (V.intrinsicHeight_le Z ((hh _).mpr (hd _))).trans (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

theorem near_marked_heights (hs : M.Smooth) (hi : x ∈ V.patch i) :
    ∃ C : ℕ, M.Near x (fun y => ∀ (Z : Subvariety X), y ∈ (Z : Set X) → y ∈ V.patch i →
      V.dimPointLie y = V.data.g Z →
      let b := pointBasisHeight V.weight V.label (V.H i y)
      b ≤ C * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b) := by
  obtain ⟨C,hC⟩ := V.near_intrinsicHeight hs hi
  refine ⟨C,hC.mono ?_⟩
  intro y h Z hy hj hm
  let e := V.transition hj (V.covers y)
  have he : e.act '' V.markedGroup y y = V.markedGroup i y := e.pointGroup_eq (V.compatibility i y y hj (V.covers y))
  have hp := V.isometry i y y hj (V.covers y)
  have hB := (V.polarized y y (V.covers y)).of_rational_isometry (V.polarized i y hj) e hp
  have hg : pointGroup V.weight V.label (e.l * V.H y y) = V.markedGroup i y :=
    (e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm.trans he
  have hb : pointBasisHeight V.weight V.label (e.l * V.H y y) = pointBasisHeight V.weight V.label (V.H i y) :=
    basisHeight_eq_of_pointGroup_eq hB (V.polarized i y hj) hg _ _
  rw [← hb]
  exact h Z y hy hm e (V.transition_integral hj (V.covers y)) hp he.ge

theorem near_intrinsicHeight_marked (hs : M.Smooth) (hi : x ∈ V.patch i) :
    ∃ C : ℕ, M.Near x (fun y => ∀ (Z : Subvariety X), y ∈ (Z : Set X) → y ∈ V.patch i →
      V.dimPointLie y = V.data.g Z → pointBasisHeight V.weight V.label (V.H i y) ≤ C * V.intrinsicHeight Z) := by
  obtain ⟨C,hC⟩ := V.near_marked_heights hs hi
  exact ⟨C,hC.mono fun _ h Z hy hj hm => (h Z hy hj hm).1⟩

end
end ZilberPink.Coordinates.Variation
