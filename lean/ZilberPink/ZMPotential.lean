import ZilberPink.ZMTails
import ZilberPink.NGMaximum

/-!
# A single vector on the path cover

On a neighborhood of a path class the potential
uses one constant vector in the marking at the
endpoint. No finiteness of the orbit is needed.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter FixedPart PathCover SplitAnalytic
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (D : Pencil V.weight V.label)

theorem potential_in_patch {x y : X} (γ : Path (M.point x) (M.point y))
    (hi : ∀ t, M.value (γ t) ∈ V.patch x) (v : Vec r) :
    D.potential (V.Q y) (V.H y y) ((V.transportChange γ).l.mulVec v) =
      D.potential (V.Q x) (V.H x y) v := by
  have hy : y ∈ V.patch x := by simpa using hi 1
  have ht : V.transportChange γ.symm = V.transition hy (V.covers y) := by
    rw [V.transportChange_in γ.symm (fun t => hi _) hy (V.covers x)]
    change V.transition (V.covers x) (V.covers x) * V.transition hy (V.covers y) = _
    rw [transition_self,one_mul]
  have hp (p : ℤ) : piece V.label (V.transportedFrame γ.symm).val p = piece V.label (V.H x y) p := by
    have h := V.transported_piece_of_transition hy (.refl _) γ.symm (by rw [transportChange_refl,one_mul,ht]) p
    simpa only [transportChange_refl_l,one_mul] using h
  have he : (V.transportChange γ.symm).v = (V.transportChange γ).l := by rw [transportChange_symm]; rfl
  rw [← he,← V.transportPotential_eq D γ.symm v]
  exact D.potential_congr fun p _ => proj_eq (V.polarized_transportedFrame γ.symm).basis
    (V.polarized _ _ hy).basis hp p v

variable {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) {z : Y}

noncomputable def coverPotential (v : Vec r) (q : Total z) : ℝ :=
  let x := M.value (e q.proj)
  D.potential (V.Q x) (V.H x x) ((V.arcChange e q.path).l.mulVec v)

theorem coverPotential_deck (a : FundamentalGroup Y z) (v : Vec r) (q : Total z) :
    V.coverPotential D e v (deck a q) = V.coverPotential D e ((V.loopMatrices e z a).mulVec v) q := by
  unfold coverPotential
  rw [arcChange_deck,Matrix.mulVec_mulVec]
  rfl

theorem coverPotential_near (v : Vec r) (q : Total z) :
    ∀ᶠ p in 𝓝 q, V.coverPotential D e v p =
      D.potential (V.Q (M.value (e q.proj))) (V.H (M.value (e q.proj)) (M.value (e p.proj)))
        ((V.arcChange e q.path).l.mulVec v) := by
  let x := M.value (e q.proj)
  let U := {y | M.value (e y) ∈ V.patch x}
  have ho : IsOpen U := (V.isOpen_latticePatch x).preimage e.continuous
  have hu : q.proj ∈ U := V.covers x
  filter_upwards [eventually_extension q ho hu] with p hp
  obtain ⟨γ,hγ,he⟩ := hp
  unfold coverPotential
  rw [← he,arcChange_trans,RationalChange.mul_l,arcChange_mk,← Matrix.mulVec_mulVec]
  exact V.potential_in_patch D (x := x) (y := M.value (e p.proj))
    (γ.map e.continuous) (fun t => hγ ⟨t,rfl⟩) _

variable {D} (hD : D.Good) {v : Vec r} (hv : star v = v) (hn : v ≠ 0)

include hD hv hn

theorem coverPotential_neg (q : Total z) : V.coverPotential D e v q < 0 := by
  let A := V.arcChange e q.path
  have hr : star (A.l.mulVec v) = A.l.mulVec v := by rw [A.star_mulVec_l,hv]
  have hh := (hD _ _ (V.polarized _ _ (V.covers (M.value (e q.proj)))) _ hr ((A⁻¹).mulVec_v_ne_zero hn)).1
  exact neg_neg_of_pos (Real.rpow_pos_of_pos hh _)

theorem continuous_coverPotential [IrreducibleSpace X] (hs : M.Smooth) :
    Continuous (V.coverPotential D e (z := z) v) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let A := V.arcChange e q.path
  have hr : star (A.l.mulVec v) = A.l.mulVec v := by rw [A.star_mulVec_l,hv]
  have h := V.continuousAt_markedPotential D hs hD (M.value (e q.proj)) hr ((A⁻¹).mulVec_v_ne_zero hn)
  have hc := h.comp_of_eq (e.continuous.comp continuous_proj).continuousAt rfl
  exact hc.congr_of_eventuallyEq (V.coverPotential_near D e v q)

end ZilberPink.Coordinates.Variation
