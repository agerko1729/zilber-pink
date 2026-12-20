import ZilberPink.ComparisonTransportPath

/-!
# Local representations from a single generic germ
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology
noncomputable section

variable {r s : ℕ}

theorem RationalChange.regularHom_act (e : RationalChange r) (G : Set (Mat r)) : RegularHom G e.act := by
  apply (MTQuotient.ofChange e).regularHom
  intro A _
  change e.l * A = e.l * A * e.v * e.l
  rw [Matrix.mul_assoc,e.vl,Matrix.mul_one]

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x y z : X}

private theorem torus_inside (V : Variation M r) (γ : Path (M.point y) (M.point x))
    (h : ∀ t, M.value (γ t) ∈ V.patch x) {b : ℂ} (hb : b ≠ 0) :
    torusOperator V.weight V.label (V.transportedFrame γ).val b = torusOperator V.weight V.label (V.H x y) b := by
  have hy : y ∈ V.patch x := by simpa using h 0
  have he : V.transportChange γ = V.transition hy (V.covers y) := by
    rw [V.transportChange_in γ h hy (V.covers x)]
    change V.transition (V.covers x) (V.covers x) * _ = _
    rw [V.transition_self,one_mul]
    rfl
  rw [V.transported_torus_eq,he]
  exact (V.near_chartRepresentation_transition hy (V.covers y)).self.2.2.2 b hb

private theorem torus_after (V : Variation M r) (γ : Path (M.point y) (M.point x)) (δ : Path (M.point x) (M.point z))
    (h : ∀ t, M.value (γ t) ∈ V.patch x) {b : ℂ} (hb : b ≠ 0) :
    torusOperator V.weight V.label (V.transportedFrame (γ.trans δ)).val b =
      (V.transportChange δ).act (torusOperator V.weight V.label (V.H x y) b) := by
  rw [V.transported_torus_eq]
  change (V.transportChange (γ.trans δ)).act _ = _
  rw [V.transportChange_trans,RationalChange.comp_act]
  exact congrArg (V.transportChange δ).act ((V.transported_torus_eq γ b).symm.trans (torus_inside V γ h hb))

variable [IrreducibleSpace X] {φ : Mat r → Mat s}

theorem LocalHodgeRepresentation.of_transported (hs : M.Smooth)
    (hφ : RegularHom (V.genericGroup z) φ)
    (h : ∀ (y : X) (γ : Path (M.point y) (M.point z)) (b : ℂ), b ≠ 0 →
      φ (torusOperator V.weight V.label (V.transportedFrame γ).val b) =
        torusOperator W.weight W.label (W.transportedFrame γ).val b) : V.LocalHodgeRepresentation W := by
  letI := M.pathConnected_points
  letI := hs.2.locPathConnected_points
  intro x
  let δ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let e := V.transportChange δ
  let f := W.transportChange δ
  have hg := V.rational_genericGroup hs x
  have he := e.regularHom_act (V.genericGroup x)
  have hf := f.reverse.regularHom_act univ
  obtain ⟨ψ,kψ⟩ := RegularHom.exists_composite he.regular hφ.regular
  obtain ⟨hψ,uψ⟩ := kψ hg he hφ (V.transport_maps_genericGroup δ)
  obtain ⟨χ,kχ⟩ := RegularHom.exists_composite hψ.regular hf.regular
  obtain ⟨hχ,uχ⟩ := kχ hg hψ hf (fun _ _ => mem_univ _)
  let U := M.value ⁻¹' (V.patch x ∩ W.patch x)
  have hu : U ∈ 𝓝 (M.point x) :=
    (M.eventually_point_iff x _).mpr ((V.openPatch x x (V.covers x)).and (W.openPatch x x (W.covers x)))
  refine ⟨x,x,χ,((M.eventually_point_iff x (· ∈ pathComponentIn U (M.point x))).mp
    (pathComponentIn_mem_nhds hu)).mono fun y hy => ?_⟩
  obtain ⟨γ,hγ⟩ := (show JoinedIn U (M.point x) (M.point y) from hy).symm
  have hi : y ∈ V.patch x ∩ W.patch x := by simpa [U] using hγ 0
  have ht (b : ℂ) (hb : b ≠ 0) : torusOperator V.weight V.label (V.H x y) b ∈ V.genericGroup x := by
    rw [← torus_inside V γ (fun t => (hγ t).1) hb]
    exact V.torus_transportedFrame γ (torusOperator_mem _ _ _ (V.transportedFrame γ).property hb)
  apply ChartRepresentation.of_group hi.1 hi.2 hg hχ
  · rintro A ⟨b,hb,ha⟩
    rw [(torusOperator_iff _ _ _ (V.polarized _ _ hi.1).basis b A).mpr ha]
    exact ht b hb
  intro b hb
  have hh := h y (γ.trans δ) b hb
  rw [torus_after V γ δ (fun t => (hγ t).1) hb,torus_after W γ δ (fun t => (hγ t).2) hb] at hh
  rw [uχ (ht b hb),Function.comp_apply,uψ (ht b hb),Function.comp_apply,hh,f.reverse_act]

theorem LocalHodgeRepresentation.of_generic_germ (hs : M.Smooth)
    (hz : V.dimPointLie z = V.data.g (whole X)) {i j : X} (h : M.Near z (V.ChartRepresentation W i j φ)) :
    V.LocalHodgeRepresentation W := by
  obtain ⟨_,hk⟩ := near_chartRepresentation_comp (near_chartRepresentation_transition h.self.1 (V.covers z)) h
  obtain ⟨ψ,hψ⟩ := near_chartRepresentation_comp hk (near_chartRepresentation_transition (W.covers z) h.self.2.1)
  have hr : RegularHom (V.genericGroup z) ψ := by
    rw [V.genericGroup_eq_of_max hs hz]
    exact hψ.self.2.2.1
  exact of_transported hs hr (fun _ γ b hb => transported_operator_eq hs hr hb (hψ.mono fun _ hw => hw.2.2.2 b hb) γ)

end Variation
end
end ZilberPink.Coordinates
