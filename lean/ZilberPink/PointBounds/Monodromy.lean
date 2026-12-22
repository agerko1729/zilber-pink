import ZilberPink.BKUCrossRank
import ZilberPink.BKUAnchorCentralizerRank
import ZilberPink.BKUFiberBranchMoving
import ZilberPink.ClosedFamilyContinuityUniqueness
import ZilberPink.MDCentral
import ZilberPink.MDDecomposition
import ZilberPink.AARReference
import ZilberPink.ComparisonGraphLocal

/-!
# Grading differences and rank loss in the monodromy Lie algebra

Work in the marking of a smooth interior point. The fixed part
theorem controls the action of the grading on the monodromy
centralizer. To determine the grading itself one must also
eliminate a possible central discrepancy.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Matrix
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)

private theorem generic_preconnected : IsPreconnected (V.genericGroup x) := by
  letI := B.M.pathConnected_points
  obtain ⟨y,_,hm⟩ := (V.group_isGreatest (whole B.X)).1
  let γ := PathConnectedSpace.somePath (B.M.point y) (B.M.point x)
  let C := V.transportedFrame γ
  have he : V.genericGroup x = pointGroup V.weight V.label C.val :=
    (V.genericGroup_eq_transport B.smooth hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  rw [he]
  exact (isConnected_pointGroup _ _ C.property).isPreconnected

/-- The conjugation difference in the centralizer is central. Its
trace on every invariant subspace is zero, so it vanishes. -/
theorem conjugate_sub_mem_monodromy {T D : Mat r} (hT : T ∈ V.genericGroup x)
    (hD : D ∈ lieSpace (V.rational_genericGroup B.smooth x))
    (hc : ∀ Z ∈ V.monodromyCentralizer x, Commute Z (T*D*T⁻¹-D)) :
    T*D*T⁻¹-D ∈ lieSpace (V.rational_algebraicMonodromy x) := by
  let G := V.rational_genericGroup B.smooth x
  let H := V.rational_algebraicMonodromy x
  have hn := H.groupNormalizer_le (V.normalMonodromy_smooth B.smooth x hT)
  have hn' : T ∈ normalizer (lieSpace G) :=
    G.groupNormalizer_le ⟨G.det_ne hT,fun _ hu => G.mul_mem _ (G.mul_mem _ hT _ hu) _ (G.inv_mem hT)⟩
  rw [V.generic_lie_eq_monodromy_sup_centralizer x] at hD
  obtain ⟨A,hA,C,hC,rfl⟩ := Submodule.mem_sup.mp hD
  let F := T*A*T⁻¹-A
  let E := T*C*T⁻¹-C
  have he : T*(A+C)*T⁻¹-(A+C) = F+E := by unfold F E;rw [mul_add,add_mul];abel
  rw [he] at hc ⊢
  have hf : F ∈ lieSpace H := (lieSpace H).sub_mem (hn.2 _ hA) hA
  have hg : E ∈ lieSpace G := (lieSpace G).sub_mem (hn'.2 _ hC.1) hC.1
  have hcen : E ∈ V.monodromyCentralizer x := by
    refine (V.monodromyCentralizer x).sub_mem ?_ hC.2
    intro Z hZ
    have hu := isUnit_iff_ne_zero.mpr hn.1
    have ht := (inv_mem_normalizer hn).2 Z hZ
    rw [T.nonsing_inv_nonsing_inv hu] at ht
    have he := congrArg (fun S : Mat r => T*S*T⁻¹) (hC.2 _ ht).eq
    change Z*(T*C*T⁻¹) = (T*C*T⁻¹)*Z
    simpa only [mul_assoc,T.mul_nonsing_inv_cancel_left _ hu,T.mul_nonsing_inv hu,mul_one] using he
  have hh (Z) (hZ : Z ∈ lie (V.genericGroup x)) : Commute Z E := by
    change Z ∈ lieSpace G at hZ
    rw [V.generic_lie_eq_monodromy_sup_centralizer x] at hZ
    obtain ⟨U,hU,W,hW,rfl⟩ := Submodule.mem_sup.mp hZ
    have h := (hc W hW.2).sub_right (hW.2 F hf).symm
    rw [add_sub_cancel_left] at h
    exact (hcen U hU).add_left h
  have hz : E = 0 := by
    apply G.eq_zero_of_central_trace (V.polarized _ _ (V.covers x)) (V.torus_subset_genericGroup x)
      (V.genericGroup_le_similitudeGroup B.smooth x) hg
      (fun _ h => G.commute_of_lie (V.generic_preconnected x) hh h)
    intro s J hJ
    have h₁ := hJ T hT
    have h₂ := hJ T⁻¹ (G.inv_mem hT)
    have h₃ := J.preserves_lie hJ hC.1
    unfold E
    rw [map_sub,trace_sub,J.l_mul _ h₂,J.l_mul _ h₃,trace_mul_comm,←mul_assoc,←J.l_mul _ h₁,
      nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (G.det_ne hT)),J.l_one,one_mul,sub_self]
  rwa [hz,add_zero]

private theorem rank_normalized (a : Fin r → ℤ) (D T : Mat r) (hD : D.det ≠ 0)
    (R : Submodule ℂ (Mat r)) (hT : T ∈ normalizer R) :
    Filtered.rank (parabolicSpace a (T*D)) R = Filtered.rank (parabolicSpace a D) R := by
  have hu := isUnit_iff_ne_zero.mpr hT.1
  have hd : (T*D).det ≠ 0 := by rw [det_mul];exact mul_ne_zero hT.1 hD
  have hl (X : Mat r) : lowerCoordinates a (T*D) X = lowerCoordinates a D (T⁻¹*X*T) := by
    funext ij
    change ((T*D)⁻¹*X*(T*D)) _ _ = (D⁻¹*(T⁻¹*X*T)*D) _ _
    rw [Matrix.mul_inv_rev]
    simp only [mul_assoc]
  have he : R.map (lowerCoordinates a (T*D)) = R.map (lowerCoordinates a D) := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      have := (inv_mem_normalizer hT).2 X hX
      rw [T.nonsing_inv_nonsing_inv hu] at this
      exact ⟨_,this,(hl X).symm⟩
    rintro _ ⟨X,hX,rfl⟩
    refine ⟨_,hT.2 X hX,?_⟩
    rw [hl]
    simp only [mul_assoc,nonsing_inv_mul _ hu,mul_one,nonsing_inv_mul_cancel_left _ _ hu]
  rw [rank_eq_finrank_lowerCoordinates a hd,rank_eq_finrank_lowerCoordinates a hD,he]

/-- Adjoin monodromy to the part of K inside the generic Lie algebra.
This sum contains the grading at the chart center and is normalized by the
generic group. The normalizer rank comparison and submodularity
then bound the rank of K intersected with monodromy. -/
private theorem moving_rank_loss {D T : Mat r} (hD : D.det ≠ 0) (hT : T ∈ V.genericGroup x)
    (hs : ∀ p, step V.label D p = step V.label (T * V.H x x) p)
    (hd : grade V.weight V.label D - grade V.weight V.label (V.H x x) ∈
      lieSpace (V.rational_algebraicMonodromy x))
    (K : Submodule ℂ (Mat r)) (hk : RationalSpace K) (hclosed : GradingLie.Closed K)
    (hgrade : grade V.weight V.label D ∈ K) (K' : Submodule ℂ (Mat r)) (hle : K ≤ K') :
    Filtered.rank (parabolicSpace V.label D) (K' ⊓ lieSpace (V.rational_algebraicMonodromy x)) +
      V.data.a (whole B.X) ≤ V.monodromyOrbitRank x + Filtered.rank (parabolicSpace V.label D) K' := by
  let G := V.rational_genericGroup B.smooth x
  let H := V.rational_algebraicMonodromy x
  let J := K ⊓ lieSpace G
  let L := J ⊔ lieSpace H
  have hb := (V.polarized x x (V.covers x)).basis
  have hu : lieSpace H ≤ lieSpace G := V.lie_algebraicMonodromy_le B.smooth x
  have hn := V.normalMonodromy_smooth B.smooth x
  have hz : grade V.weight V.label (V.H x x) ∈ lieSpace G :=
    lieSpace_mono (V.markedGroup_rational (V.covers x)) G (pointGroup_le _ _ _ G (V.torus_subset_genericGroup x))
      (grade_mem_lie _ _ _ hb)
  have hy : grade V.weight V.label D ∈ lieSpace G := by
    simpa only [sub_add_cancel] using (lieSpace G).add_mem (hu hd) hz
  have hy' : grade V.weight V.label D ∈ L := Submodule.mem_sup_left (show _ ∈ J from ⟨hgrade,hy⟩)
  have hz' : grade V.weight V.label (V.H x x) ∈ L := by
    simpa using L.sub_mem hy' (Submodule.mem_sup_right hd)
  have hr : RationalSpace L := by
    intro σ X hX
    obtain ⟨A,hA,C,hC,rfl⟩ := Submodule.mem_sup.mp hX
    exact Submodule.mem_sup.mpr ⟨_,⟨hk σ _ hA.1,G.map_mem_lie σ hA.2⟩,_,H.map_mem_lie σ hC,by ext;simp⟩
  have hc : GradingLie.Closed L := by
    intro X hX Y hY
    obtain ⟨A,hA,U,hU,rfl⟩ := Submodule.mem_sup.mp hX
    obtain ⟨C,hC,W,hW,rfl⟩ := Submodule.mem_sup.mp hY
    have hc' : A*C-C*A ∈ J := ⟨hclosed _ hA.1 _ hC.1,G.commutator_mem_lie hA.2 hC.2⟩
    have h₁ := V.monodromy_bracket_mem x hn hA.2 hW
    have h₂ := V.monodromy_bracket_mem x hn hC.2 hU
    have h₃ := H.commutator_mem_lie hU hW
    refine Submodule.mem_sup.mpr ⟨_,hc',_,(lieSpace H).add_mem ((lieSpace H).sub_mem h₁ h₂) h₃,?_⟩
    simp only [mul_add,add_mul]
    abel
  have ht := (torus_le_pointGroup _ _ _).trans (GradingLie.point_normalizes hb hr hc hz')
  have hL := V.generic_normalizes_of_monodromy x hr le_sup_right (sup_le inf_le_right hu) ht
  let F := parabolicSpace V.label D
  have hdom : V.data.a (whole B.X) ≤ Filtered.rank F (K' ⊔ lieSpace H) := by
    rw [V.domain_eq_generic_rank x,←G.rank_mul _ hb hT,←parabolicSpace_eq_of_step_eq hs]
    exact (filtered_rank_le_of_normalizes_grading G hD hy hL hy').trans
      (Filtered.rank_mono F (sup_le_sup_right (inf_le_left.trans hle) _))
  have hmon : Filtered.rank F (lieSpace H) = V.monodromyOrbitRank x := by
    unfold F
    rw [parabolicSpace_eq_of_step_eq hs,rank_normalized _ _ _ hb _ (H.groupNormalizer_le (hn hT))]
    rfl
  have hm := Filtered.rank_submodular F K' (lieSpace H)
  rw [hmon] at hm
  exact (add_le_add_right hdom _).trans (by rw [add_comm,add_comm (V.monodromyOrbitRank x)];exact hm)

/-- As for the torus operator, a real map of polarized flags
intertwines the two grading operators. -/
private theorem grade_conjugate {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {A D T : Mat r} (hA : Polarized w a Q A) (hD : Polarized w a Q D)
    (ht : T.det ≠ 0) (hT : T.map (starRingEnd ℂ) = T)
    (hf : ∀ p, T.mulVec '' step a A p = step a D p) :
    grade w a D = T * grade w a A * T⁻¹ := by
  let L := D⁻¹*T*A
  have hblock (i j) (h : a i ≠ a j) : L i j = 0 := by
    rcases lt_or_gt_of_ne h with h | h
    · exact Tensor.transport_zero hD hf h
    simpa only [hT] using Tensor.conj_transport_zero hA hD hf h
  let S := diagonal (fun j => ((2*a j-w:ℤ):ℂ))
  have he : S*L = L*S := by
    ext i j
    simp only [S,diagonal_mul,mul_diagonal]
    by_cases h : a i = a j
    · rw [h,mul_comm]
    rw [hblock i j h,mul_zero,zero_mul]
  have hh : grade w a D * T = T * grade w a A := by
    change D*S*D⁻¹*T = T*(A*S*A⁻¹)
    calc
      _ = D*(S*L)*A⁻¹ := by simp only [L,mul_assoc,A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hA.basis),mul_one]
      _ = D*(L*S)*A⁻¹ := by rw [he]
      _ = _ := by simp only [L,mul_assoc,D.mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hD.basis)]
  rw [←hh,mul_assoc,T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht),mul_one]

/-- The loss calculation holds in every marking by path transport. -/
theorem transported_moving_loss {y : B.X} (γ : Path (B.M.point y) (B.M.point x)) :
    let H := lieSpace (V.rational_algebraicMonodromy x)
    let D := (V.transportedFrame γ).val
    grade V.weight V.label D - grade V.weight V.label (V.H x x) ∈ H ∧
      ∀ K : Submodule ℂ (Mat r), RationalSpace K → GradingLie.Closed K → grade V.weight V.label D ∈ K →
      ∀ L : Submodule ℂ (Mat r), K ≤ L →
        Filtered.rank (parabolicSpace V.label D) (L ⊓ H) + V.data.a (whole B.X) ≤
          V.monodromyOrbitRank x + Filtered.rank (parabolicSpace V.label D) L := by
  let D := (V.transportedFrame γ).val
  let G := V.rational_genericGroup B.smooth x
  have hA := V.polarized x x (V.covers x)
  have hD := V.polarized_transportedFrame γ
  obtain ⟨_,T,hT',hs⟩ := V.transportedFrame_mem_hodgeDomain B.smooth γ
  obtain ⟨hT,hr⟩ := JoinedIn.target_mem hT'
  have hg : grade V.weight V.label D = T*grade V.weight V.label (V.H x x)*T⁻¹ :=
    grade_conjugate hA hD (G.det_ne hT) hr
      (fun p => (columnSpace_mul _ _ _).symm.trans (hs p).symm)
  have hc : ∀ Z ∈ V.monodromyCentralizer x,
      Commute Z (grade V.weight V.label D-grade V.weight V.label (V.H x x)) := by
    intro Z hZ
    apply Eq.symm
    apply ClosedFamily.commutes_difference hA.basis hD.basis
    exact fun t ht => (V.conjugate_of_mem_centralizer x γ hZ ht).symm
  have hd : grade V.weight V.label (V.H x x) ∈ lieSpace G :=
    lieSpace_mono (V.markedGroup_rational (V.covers x)) G (pointGroup_le _ _ _ G (V.torus_subset_genericGroup x))
      (grade_mem_lie _ _ _ (V.polarized x x (V.covers x)).basis)
  have h : grade V.weight V.label D - grade V.weight V.label (V.H x x) ∈
      lieSpace (V.rational_algebraicMonodromy x) := by
    rw [hg] at hc ⊢
    exact V.conjugate_sub_mem_monodromy x hT hd hc
  exact ⟨h,moving_rank_loss V x hD.basis hT hs h⟩

/-- On a small path-connected neighborhood one can use a path
inside the marking chart. It recovers both the grading and the flag. -/
theorem near_path_frame : B.M.Near x fun y =>
    ∃ γ : Path (B.M.point y) (B.M.point x),
      grade V.weight V.label (V.transportedFrame γ).val = grade V.weight V.label (V.H x y) ∧
      parabolicSpace V.label (V.transportedFrame γ).val = parabolicSpace V.label (V.H x y) := by
  letI := B.smooth.2.locPathConnected_points
  let U := B.M.value ⁻¹' V.patch x
  have hu : U ∈ 𝓝 (B.M.point x) :=
    (B.M.eventually_point_iff x _).mpr (V.openPatch x x (V.covers x))
  have h₁ := (B.M.eventually_point_iff x (· ∈ pathComponentIn U (B.M.point x))).mp
    (pathComponentIn_mem_nhds hu)
  apply h₁.mono
  intro y hy
  obtain ⟨γ,hγ⟩ := (show JoinedIn U (B.M.point x) (B.M.point y) from hy).symm
  have hi : y ∈ V.patch x := by simpa [U] using hγ 0
  have he : V.transportChange γ = V.transition hi (V.covers y) := by
    rw [V.transportChange_in γ hγ hi (V.covers x)]
    change V.transition (V.covers x) (V.covers x) * _ = _
    rw [V.transition_self,one_mul]
    rfl
  let e := V.transition hi (V.covers y)
  have ht : (V.transportedFrame γ).val = e.l * V.H y y := by
    change (V.transportChange γ).l * V.H y y = _
    rw [he]
  refine ⟨γ,?_,?_⟩
  · have hb := V.polarized y y (V.covers y)
    have hd := V.polarized x y hi
    rw [←e.act_grade V.weight hb.basis hd.basis (V.compatibility _ _ _ hi (V.covers y))]
    exact (e.act_grade V.weight hb.basis (V.transportedFrame γ).property
      (by intro p;rw [ht];exact (columnSpace_mul _ _ _).symm)).symm
  apply parabolicSpace_eq_of_step_eq
  intro p
  rw [ht]
  exact (columnSpace_mul _ _ _).trans (V.transition_step hi (V.covers y) p)

/-- In a flat marking, variation of the grading lies entirely in
the monodromy Lie algebra. Intersecting any rational Lie subalgebra
containing the grading with monodromy loses at least the fixed
contribution to the generic orbit dimension. -/
private theorem near_moving_loss_of_le :
    let H := lieSpace (V.rational_algebraicMonodromy x)
    B.M.Near x fun y => grade V.weight V.label (V.H x y) - grade V.weight V.label (V.H x x) ∈ H ∧
      ∀ K : Submodule ℂ (Mat r), RationalSpace K → GradingLie.Closed K → grade V.weight V.label (V.H x y) ∈ K →
      ∀ L : Submodule ℂ (Mat r), K ≤ L →
        Filtered.rank (parabolicSpace V.label (V.H x y)) (L ⊓ H) + V.data.a (whole B.X) ≤
          V.monodromyOrbitRank x + Filtered.rank (parabolicSpace V.label (V.H x y)) L := by
  refine (V.near_path_frame x).mono ?_
  rintro y ⟨γ,hg,hF⟩
  simpa only [hg,hF] using V.transported_moving_loss x γ

theorem near_moving_loss :
    let H := lieSpace (V.rational_algebraicMonodromy x)
    B.M.Near x fun y => grade V.weight V.label (V.H x y) - grade V.weight V.label (V.H x x) ∈ H ∧
      ∀ K : Submodule ℂ (Mat r), RationalSpace K → GradingLie.Closed K → grade V.weight V.label (V.H x y) ∈ K →
        Filtered.rank (parabolicSpace V.label (V.H x y)) (K ⊓ H) + V.data.a (whole B.X) ≤
          V.monodromyOrbitRank x + Filtered.rank (parabolicSpace V.label (V.H x y)) K :=
  (V.near_moving_loss_of_le x).mono fun _ h => ⟨h.1,fun K hr hc hg => h.2 K hr hc hg K le_rfl⟩

/-- For a super-space of the point Lie algebra no rationality or
closure under brackets is needed. -/
theorem near_relative_rank :
    let D := lieSpace (V.rational_algebraicMonodromy x)
    B.M.Near x (fun y =>
      grade V.weight V.label (V.H x y) - grade V.weight V.label (V.H x x) ∈ D ∧
      ∀ (hy : y ∈ V.patch x) (K : Submodule ℂ (Mat r)), V.chartLieSpace hy ≤ K →
        let F := parabolicSpace V.label (V.H x y)
        Filtered.rank F (K ⊓ D) ≤ V.monodromyOrbitRank x + Filtered.rank F K - V.data.a (whole B.X)) := by
  refine (V.near_moving_loss_of_le x).mono fun y h => ⟨h.1,fun hy K hk => ?_⟩
  let P := V.markedGroup_rational hy
  exact le_sub_iff_add_le.mpr (h.2 (lieSpace P) (GradingLie.rational_lie P) (GradingLie.closed_lie P)
    (grade_mem_lie _ _ _ (V.polarized _ _ hy).basis) K hk)

end
end ZilberPink.Coordinates.Variation
