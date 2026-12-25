import ZilberPink.Geometric.Centralizer
import ZilberPink.GradingOrbit
import ZilberPink.OrbitLoss.Level
import ZilberPink.SpinProductRepresented

/-!
# Monodromy ideals of small filtered rank

All tests use complex Lie algebras with rational subspaces. We allow
overlapping ideals and require no action of the full group on them.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set Matrix
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)

structure SmallIdeal (J : Submodule ℂ (Mat r)) : Prop where
  rational : RationalSpace J
  sub : J ≤ N
  bracket : ∀ A ∈ N, ∀ T ∈ J, A*T - T*A ∈ J
  rank_le : Filtered.rank (parabolicSpace V.label (V.H z z)) J ≤ 1

def SmallIdeals : Prop :=
  ∃ (n : ℕ) (J : Fin n → Submodule ℂ (Mat r)), (∀ i, SmallIdeal (B := B) V z (J i)) ∧ ⨆ i, J i = N

variable {V z} {J : Submodule ℂ (Mat r)}

theorem generic_normalizes_ideal (hr : RationalSpace J) (hj : J ≤ N)
    (hi : ∀ A ∈ N, ∀ T ∈ J, A*T - T*A ∈ J) : V.genericGroup z ⊆ normalizer J := by
  obtain ⟨_,y,_,hy,he⟩ := V.exists_genericGroup_near B.smooth (V.openPatch z z (V.covers z))
  have hs := OrbitLoss.monodromy_ideal_stable V z hj hi
  rw [←he]
  apply (rational_normalizer hr).pointGroup_subset_of_lie (V.polarized z y hy).basis
  intro X hX
  have ha : X ∈ lie (V.genericGroup z) := by rw [←he]; exact hX
  exact lie_normalizer_iff.mpr (hs _ ha)

theorem SmallIdeal.normalizes (h : SmallIdeal (B := B) V z J) : V.genericGroup z ⊆ normalizer J :=
  generic_normalizes_ideal h.rational h.sub h.bracket

private theorem rank_move {H T : Mat r} {A D : Submodule ℂ (Mat r)} (a : Fin r → ℤ)
    (hH : H.det ≠ 0) (hT : T.det ≠ 0) (h : ∀ X ∈ A, T * X * T⁻¹ ∈ D) :
    Filtered.rank (parabolicSpace a H) A ≤ Filtered.rank (parabolicSpace a (T*H)) D := by
  have hd : (T*H).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hT hH
  have hl : A.map (lowerCoordinates a H) ≤ D.map (lowerCoordinates a (T*H)) := by
    rintro _ ⟨X,hX,rfl⟩
    refine ⟨_,h X hX,?_⟩
    funext ij
    change ((T*H)⁻¹ * (T*X*T⁻¹) * (T*H)) _ _ = (H⁻¹*X*H) _ _
    simp only [Matrix.mul_inv_rev,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hT)]
  rw [rank_eq_finrank_lowerCoordinates a hH,rank_eq_finrank_lowerCoordinates a hd]
  exact_mod_cast Submodule.finrank_mono hl

theorem SmallIdeals.at_point (h : SmallIdeals (B := B) V z) (x : B.X) : SmallIdeals (B := B) V x := by
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
  let e := V.transportChange γ
  have hf := e.maps_lie (V.transport_maps_algebraicMonodromy γ)
  have hg := V.transport_maps_algebraicMonodromy γ.symm
  rw [V.transportChange_symm] at hg
  have hb := e.reverse.maps_lie hg
  obtain ⟨n,J,hJ,hN⟩ := h
  let L := sandwich e.v e.l
  let K := fun i => (J i).map L
  have hm (i) (T : Mat r) : T ∈ K i ↔ e.act T ∈ J i := by
    constructor
    · rintro ⟨A,hA,rfl⟩
      change e.act (e.reverse.act A) ∈ J i
      rwa [e.act_reverse]
    exact fun ht => ⟨_,ht,e.reverse_act T⟩
  refine ⟨n,K,fun i => ?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · intro σ A hA
      rw [hm]
      simpa only [RationalChange.act,Matrix.map_mul,e.map_l_aut,show e.v.map σ = e.v from e.reverse.map_l_aut σ]
        using (hJ i).rational σ _ ((hm _ _).mp hA)
    · rintro _ ⟨A,ht,rfl⟩
      exact hb ((hJ i).sub ht)
    · intro A hA T hT
      rw [hm]
      change sandwich e.l e.v (A*T - T*A) ∈ J i
      rw [map_sub]
      change e.act (A*T) - e.act (T*A) ∈ J i
      rw [e.act_mul,e.act_mul]
      exact (hJ i).bracket _ (hf hA) _ ((hm _ _).mp hT)
    obtain ⟨_,T,hT,ht⟩ := V.transportedFrame_mem_hodgeDomain B.smooth γ
    have ht' : ∀ p, step V.label (e.l * V.H x x) p = step V.label (T * V.H z z) p := ht
    have hr := rank_move V.label (V.polarized x x (V.covers x)).basis e.det_left_ne_zero
      (A := K i) (D := J i) (fun A hA => by rw [inv_eq_right_inv e.lv]; exact (hm _ _).mp hA)
    rw [parabolicSpace_eq_of_step_eq ht'] at hr
    have hu := (hJ i).normalizes (realIdentityGroup_subset hT)
    have hd : (T * V.H z z).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hu.1 (V.polarized z z (V.covers z)).basis
    have hv := inv_mem_normalizer hu
    have hs := rank_move V.label hd hv.1 hv.2
    rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hu.1)] at hs
    exact hr.trans (hs.trans (hJ i).rank_le)
  change ⨆ i, (J i).map L = _
  rw [←Submodule.map_iSup,hN]
  refine le_antisymm ?_ (fun A hA => ⟨_,hf hA,e.reverse_act A⟩)
  rintro _ ⟨A,ht,rfl⟩
  exact hb ht

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Testing only rationally simple ideals

Inside the monodromy algebra, a rational ideal and its rational
centralizer span the algebra. A nonzero ideal cannot centralize
itself. Induction therefore gives a finite spanning family.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set
open private OrbitLoss.ideal_trans from ZilberPink.OrbitLoss.Level
noncomputable section
variable {B : ModelObj} {r : ℕ}

private def central (J : Submodule ℂ (Mat r)) : Submodule ℂ (Mat r) where
  carrier := {T | ∀ A ∈ J, Commute A T}
  zero_mem' := fun A _ => Commute.zero_right A
  add_mem' := fun hu hv A ha => (hu A ha).add_right (hv A ha)
  smul_mem' := by
    intro c T h A ha
    change A * (c • T) = (c • T) * A
    rw [mul_smul_comm,smul_mul_assoc,(h A ha).eq]

private theorem rational_central {J : Submodule ℂ (Mat r)} (hr : RationalSpace J) :
    RationalSpace (central J) := by
  intro σ T hT A hA
  have he := congrArg (fun X : Mat r => X.map σ) (hT _ (hr σ.symm A hA)).eq
  have ha : (A.map σ.symm).map σ = A := by ext; simp
  change A * T.map σ = T.map σ * A
  simpa only [Matrix.map_mul,ha] using he

variable (V : Variation B.M r) (z : B.X)
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)

private theorem central_proper {J : Submodule ℂ (Mat r)} (hj : J ≤ N)
    (hi : ∀ A ∈ N, ∀ T ∈ J, A*T - T*A ∈ J) (hn : J ≠ ⊥) : ¬ J ≤ central J := by
  intro hc
  apply hn
  refine bot_unique fun T ht => ?_
  have hz : T ∈ V.monodromyCentralizer z := by
    intro X hX
    obtain ⟨Y,hY,he⟩ := V.ideal_split z hj hi hX
    simpa only [sub_add_cancel] using (he T ht).symm.add_left (hc ht Y hY)
  exact Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z B.smooth (B.M.fixedPart B.smooth))
    T (hj ht) hz

/-- A single marking suffices. Simplicity is over the rationals,
and the filtered rank may be zero. -/
theorem SmallIdeals.of_simple
    (h : ∀ J : Submodule ℂ (Mat r), RationalSpace J → J ≤ N →
      (∀ A ∈ N, ∀ T ∈ J, A*T - T*A ∈ J) → J ≠ ⊥ → NoProperRationalIdeal J →
      Filtered.rank (parabolicSpace V.label (V.H z z)) J ≤ 1) : SmallIdeals (B := B) V z := by
  classical
  letI := V.isSemisimple_monodromyLie B.smooth z
  have aux : ∀ K : Submodule ℂ (Mat r), RationalSpace K → K ≤ N →
      (∀ A ∈ N, ∀ T ∈ K, A*T - T*A ∈ K) →
      ∃ (n : ℕ) (J : Fin n → Submodule ℂ (Mat r)), (∀ i, SmallIdeal (B := B) V z (J i)) ∧ K ≤ ⨆ i, J i := by
    intro K
    induction K using WellFoundedLT.induction with
    | ind K ih =>
      intro hr hk hi
      by_cases he : K = ⊥
      · exact ⟨0,Fin.elim0,fun i => i.elim0,he.trans_le bot_le⟩
      by_cases hs : NoProperRationalIdeal K
      · exact ⟨1,fun _ => K,fun _ => ⟨hr,hk,hi,h K hr hk hi he hs⟩,le_iSup (fun _ : Fin 1 => K) 0⟩
      unfold NoProperRationalIdeal at hs
      push Not at hs
      obtain ⟨J,hj,hjk,hb,hn,hne⟩ := hs
      have hl := hjk.trans hk
      have hb' := OrbitLoss.ideal_trans (V.monodromyLie z) hk hi hjk hb
      let H := K ⊓ central J
      have ht : H < K := lt_of_le_of_ne inf_le_left fun heq =>
        central_proper V z hl hb' hn (hjk.trans (heq.ge.trans inf_le_right))
      have hH : ∀ X ∈ N, ∀ T ∈ H, X*T - T*X ∈ H := by
        intro X hX T hT
        refine ⟨hi X hX T hT.1,fun A hA => ?_⟩
        obtain ⟨Y,hY,hc⟩ := V.ideal_split z hl hb' hX
        have hc' : X*T - T*X = (X-Y)*T - T*(X-Y) := by
          rw [sub_mul,mul_sub,(hT.2 Y hY).eq,sub_sub_sub_cancel_right]
        rw [hc']
        exact ((hc A hA).mul_right (hT.2 A hA)).sub_right ((hT.2 A hA).mul_right (hc A hA))
      have hR : RationalSpace H := fun σ T hT => ⟨hr σ T hT.1,rational_central hj σ T hT.2⟩
      obtain ⟨n,P,hP,hp⟩ := ih J (lt_of_le_of_ne hjk hne) hj hl hb'
      obtain ⟨m,Q,hQ,hq⟩ := ih H ht hR (inf_le_left.trans hk) hH
      let R := Fin.append P Q
      refine ⟨n+m,R,fun i => ?_,?_⟩
      · induction i using Fin.addCases with
        | left i => simpa only [R,Fin.append_left] using hP i
        | right i => simpa only [R,Fin.append_right] using hQ i
      have hp' : J ≤ ⨆ i, R i := hp.trans (iSup_le fun i => by
        simpa only [R,Fin.append_left] using le_iSup R (Fin.castAdd m i))
      have hq' : H ≤ ⨆ i, R i := hq.trans (iSup_le fun i => by
        simpa only [R,Fin.append_right] using le_iSup R (Fin.natAdd n i))
      intro X hX
      obtain ⟨Y,hY,hc⟩ := V.ideal_split z hl hb' (hk hX)
      rw [← sub_add_cancel X Y]
      exact (⨆ i, R i).add_mem (hq' ⟨K.sub_mem hX (hjk hY),hc⟩) (hp' hY)
  obtain ⟨n,J,hJ,he⟩ := aux N (GradingLie.rational_lie _) le_rfl
    (fun _ ha _ ht => (V.rational_algebraicMonodromy z).commutator_mem_lie ha ht)
  exact ⟨n,J,hJ,le_antisymm (iSup_le fun i => (hJ i).sub) he⟩

end
end ZilberPink.Coordinates.ModelConjugation

/-! ## Individually rational ternary ideals have filtered rank at most one -/

namespace ZilberPink.Coordinates.ModelConjugation
open Module Set Fuchsian.SpinSquare.Dimension
open private opposite_inf finrank_le_of_conj from ZilberPink.GradingOrbit
open private matrix_conjugate from ZilberPink.SpinDimensionConjugate
noncomputable section
variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}
local notation "N" => lieSpace (V.rational_algebraicMonodromy z)

/-- The positive and negative Hodge directions in a rational
monodromy ideal are disjoint and interchanged by conjugation. -/
theorem SmallIdeal.of_dim {J : Submodule ℂ (Mat r)} (hr : RationalSpace J) (hj : J ≤ N)
    (hi : ∀ A ∈ N, ∀ T ∈ J, A*T - T*A ∈ J) (hd : finrank ℂ J ≤ 3) : SmallIdeal (B := B) V z J := by
  refine ⟨hr,hj,hi,?_⟩
  have h := V.polarized z z (V.covers z)
  obtain ⟨W⟩ := exists_weights V.label
  let p := negative V.weight (V.H z z) W
  let q := positive V.weight (V.H z z) W
  have hp : J.map p ≤ J := by
    rintro _ ⟨X,hX,rfl⟩
    unfold p
    rw [negative_apply]
    apply J.sum_mem
    intro k _
    apply J.smul_mem
    change torusOperator V.weight V.label (V.H z z) (W.z k) * X *
      torusOperator V.weight V.label (V.H z z) (W.z k)⁻¹ ∈ J
    rw [←torusOperator_inverse _ _ h.basis (W.valid k)]
    exact (generic_normalizes_ideal (B := B) hr hj hi
      (V.torus_subset_genericGroup z (torusOperator_mem _ _ _ h.basis (W.valid k)))).2 X hX
  have hc (X : Mat r) (hx : X ∈ J) : X.map (starRingEnd ℂ) ∈ J := hr (starRingAut (R := ℂ)) X hx
  have hq : J.map q ≤ J := by
    rintro _ ⟨X,hX,rfl⟩
    rw [show q = _ from rfl,positive_eq_conj W h]
    exact hc _ (hp ⟨_,hc _ hX,rfl⟩)
  have he : finrank ℂ (J.map p) ≤ finrank ℂ (J.map q) := by
    apply finrank_le_of_conj
    rintro _ ⟨X,hX,rfl⟩
    refine ⟨_,hc _ hX,?_⟩
    rw [show q = positive V.weight (V.H z z) W from rfl,positive_eq_conj W h,
      show (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X by ext; simp]
  have hh := Submodule.finrank_mono (sup_le hp hq)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq (J.map p) (J.map q)
  have hn := Filtered.map_add_kernel p J
  rw [show J.map p ⊓ J.map q = ⊥ from opposite_inf W h.basis J,finrank_bot] at hs
  rw [show p.ker = _ from negative_ker W h.basis] at hn
  unfold Filtered.rank
  omega

theorem SmallIdeals.of_ternary (D : V.MonodromySplit B.smooth z) (h : TernaryIdeals (A := B) D) :
    SmallIdeals (B := B) V z := by
  obtain ⟨n,J,hJ,he,_⟩ := Fuchsian.FrickeIdeal.ideal_decomposition D
  let M := D.movingLie ℂ
  let L := M.toSubmodule.subtype.comp (D.movingLieEquiv ℂ).toLinearMap
  let K := fun i => (D.idealCoordinates (J i)).map L
  have hm : M.toSubmodule = N := congrArg LieSubalgebra.toSubmodule D.movingLie_complex
  refine ⟨n,K,fun i => ?_,?_⟩
  · obtain ⟨hd,hr⟩ := h _ (hJ i)
    refine SmallIdeal.of_dim ?_ ?_ ?_ ((Submodule.finrank_map_le _ _).trans_eq hd)
    · rintro σ _ ⟨v,hv,rfl⟩
      exact ⟨_,hr σ v hv,matrix_conjugate D.E σ v⟩
    · rintro _ ⟨v,_,rfl⟩
      exact hm.le (D.movingLieEquiv ℂ v).property
    rintro X hX _ ⟨v,hv,rfl⟩
    let T : M := ⟨X,hm.ge hX⟩
    obtain ⟨u,hu⟩ := (D.movingLieEquiv ℂ).surjective ⁅T,D.movingLieEquiv ℂ v⁆
    refine ⟨u,?_,congrArg Subtype.val hu⟩
    change D.movingLieEquiv ℂ u ∈ J i
    rw [hu]
    exact (J i).lie_mem hv
  change ⨆ i, (D.idealCoordinates (J i)).map L = _
  rw [←Submodule.map_iSup,he,Submodule.map_top,←hm]
  exact (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
    (D.movingLieEquiv ℂ).surjective)).trans (Submodule.range_subtype _)

end
end ZilberPink.Coordinates.ModelConjugation
