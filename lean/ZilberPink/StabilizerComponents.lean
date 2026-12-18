import ZilberPink.CompactOrbits
import ZilberPink.ComponentAction
import ZilberPink.StabilizerSpecial
import ZilberPink.StabilizerTensor

/-!
# Stabilizer counts from one weight-zero representation

In the full integral isometry group, a spanning family of the
stabilizer gives a bounded tensor. On the orbit locus of this
tensor the full stabilizer has at least its original order.
On each component through the original point, transport to a
generic point then identifies the full stabilizers. Intersecting
with the prescribed level handles subgroups that need not be
normal in the full group.
-/

namespace ZilberPink.Coordinates

open Set Tensor PolarizedQuotient

variable {r : ℕ} {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem exists_stabilizer_family (G : Subgroup (RationalChange r)) :
    ∃ E : Slot r 2 → RationalChange r, (∀ c, E c ∈ G) ∧
      ∀ T : Mat r, (∀ c, Commute T (E c).l) → ∀ e ∈ G, Commute T e.l := by
  classical
  let S := RationalChange.l '' (G : Set (RationalChange r))
  let k := Module.finrank ℂ (Submodule.span ℂ S)
  obtain ⟨b, hb, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ S
  choose D hD hl using hb
  have hk : k ≤ Fintype.card (Slot r 2) := by
    refine (Submodule.finrank_le _).trans ?_
    simp only [Mat, Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin,
      Slot, Fintype.card_fun, Fintype.card_option, pow_two]
    exact Nat.mul_le_mul (Nat.le_succ r) (Nat.le_succ r)
  let j := (Fin.castLEEmb hk).trans (Fintype.equivFin (Slot r 2)).symm.toEmbedding
  let E := Function.extend j D (fun _ => 1)
  have hj (i : Fin k) : E (j i) = D i := j.injective.extend_apply _ _ _
  refine ⟨E, ?_, fun T ht e he' => ?_⟩
  · intro c
    by_cases hc : ∃ i, j i = c
    · obtain ⟨i, rfl⟩ := hc
      rw [hj]
      exact hD i
    · rw [show E c = 1 from Function.extend_apply' D _ c hc]
      exact G.one_mem
  have hm : e.l ∈ Submodule.span ℂ (range b) := he.symm ▸ Submodule.subset_span ⟨e, he', rfl⟩
  apply LinearMap.eqOn_span (f := LinearMap.mulLeft ℂ T) (g := LinearMap.mulRight ℂ T) _ hm
  rintro _ ⟨i, rfl⟩
  rw [← hl i, ← hj]
  exact ht (j i)

private theorem exists_stabilizer_word
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (hn : Q.det ≠ 0) (w : ℤ) (a : Fin r → ℤ) :
    ∃ K : ℕ, ∀ (B : Mat r) (hB : Polarized w a Q B), ∃ v : Word r 2 1 → ℂ,
      IntegralVec v ∧ (pair 2 1 Q v v).re ≤ K ∧ Balanced w a B v ∧
        ∀ (C : Mat r) (hC : Polarized w a Q C), Balanced w a C v →
          flagStabilizer Γ ⟨B, hB.mem_polarizedFrames⟩ ≤ flagStabilizer Γ ⟨C, hC.mem_polarizedFrames⟩ := by
  obtain ⟨K, hK⟩ := exists_commutation_word hn
  refine ⟨K, fun B hB => ?_⟩
  let b : polarizedFrames w a Q := ⟨B, hB.mem_polarizedFrames⟩
  obtain ⟨E, hE, hs⟩ := exists_stabilizer_family (flagStabilizer Γ b)
  obtain ⟨v, hv, hk, he⟩ := hK (fun j => (E j).l) (fun j => (hI _ (hE j).1).1)
    (fun j => hQ _ (hE j).1)
  refine ⟨v, hv, hk, (he _ _ _ hB).mpr ?_, fun C hC hc e h => ?_⟩
  · intro T hT j
    exact ((mem_flagStabilizer_iff_commute (C := b) hQ hB (fun _ => rfl) _).mp (hE j)).2 T hT
  apply (mem_flagStabilizer_iff_commute (C := ⟨C, hC.mem_polarizedFrames⟩) hQ hC (fun _ => rfl) _).mpr
  exact ⟨h.1, fun T ht => hs T ((he _ _ _ hC).mp hc T ht) e h⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {z : X} (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)

include hQ hI

omit [IrreducibleSpace X] in
private theorem exists_largest_isometry_group :
    ∃ Λ : Subgroup (RationalChange r), Γ ≤ Λ ∧ ∀ e, e ∈ Λ ↔ e.integral ∧
      ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u := by
  let Λ : Subgroup (RationalChange r) :=
    { carrier := {e | e.integral ∧ ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u}
      one_mem' := ⟨hI _ Γ.one_mem, hQ _ Γ.one_mem⟩
      mul_mem' := by
        intro e f he hf
        refine ⟨RationalChange.integral_comp he.1 hf.1, fun v u => ?_⟩
        rw [RationalChange.mul_l, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, he.2, hf.2]
      inv_mem' := by
        intro e he
        refine ⟨⟨he.1.2, he.1.1⟩, fun v u => ?_⟩
        rw [RationalChange.inv_l, ← he.2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e.lv,
          Matrix.one_mulVec, Matrix.one_mulVec] }
  exact ⟨Λ, fun e he => ⟨hI e he, hQ e he⟩, fun _ => Iff.rfl⟩

private theorem exists_stabilizer_orbit
    (hfull : ∀ e : RationalChange r, e.integral →
      (∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u) → e ∈ Γ) :
    ∃ K : ℕ, ∀ x, ∃ A ∈ V.boundedOrbits 2 1 K, x ∈ A ∧
      ∀ y ∈ A, V.periodStabilizerCount hΓ x ≤ V.periodStabilizerCount hΓ y := by
  letI := M.pathConnected_points
  have hz := V.polarized _ _ (V.covers z)
  obtain ⟨K, hk⟩ := exists_stabilizer_word hQ hI hz.nondegenerate V.weight V.label
  refine ⟨K, fun x => ?_⟩
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  have hB := V.polarized_transportedFrame γ
  obtain ⟨v, hv, hK, hb, he⟩ := hk _ hB
  have hs := Twist.supported_of_balanced hB.basis hb
  refine ⟨V.orbitLocus z v, ⟨z, v, hv, hs, ?_, rfl⟩, ?_, fun y hy => ?_⟩
  · rw [Twist.pairing_proj _ hs]
    exact hK
  · let e := V.transportChange γ
    apply (V.mem_orbitLocus_iff (V.covers x)).mpr
    refine ⟨_, ⟨e, V.transportChange_integral γ, V.transportChange_isometry γ, rfl⟩, ?_⟩
    exact hb.change e.reverse hB.basis (V.polarized _ _ (V.covers x)).basis
      (fun p => e.reverse_image (columnSpace_mul _ _ _).symm)
  obtain ⟨_, ⟨e, hei, heq, rfl⟩, hbal⟩ := (V.mem_orbitLocus_iff (V.covers y)).mp hy
  have hy' := V.polarized _ _ (V.covers y)
  have hC := hy'.of_rational_isometry hz e heq
  let C : polarizedFrames V.weight V.label (V.Q z) := ⟨e.l * V.H y y, hC.mem_polarizedFrames⟩
  have hcv : Balanced V.weight V.label C.val v := by
    have h := hbal.change e hy'.basis hC.basis (b := V.label) (fun _ => (columnSpace_mul _ _ _).symm)
    rwa [Matrix.mulVec_mulVec, ← rho_mul, e.lv, rho_one, Matrix.one_mulVec] at h
  let η := PathConnectedSpace.somePath (M.point y) (M.point z)
  let D : polarizedFrames V.weight V.label (V.Q z) :=
    ⟨(V.transportedFrame η).val, (V.polarized_transportedFrame η).mem_polarizedFrames⟩
  let f := V.transportChange η
  have hi := V.transportChange_integral η
  have hh : e.comp f.reverse ∈ Γ := by
    refine hfull _ (RationalChange.integral_comp hei ⟨hi.2, hi.1⟩) (fun s t => ?_)
    change pairing _ ((e.l * f.v).mulVec s) ((e.l * f.v).mulVec t) = _
    have hp : ∀ v u, pairing (V.Q z) (f.l.mulVec v) (f.l.mulVec u) = pairing (V.Q y) v u :=
      V.transportChange_isometry η
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heq, ← hp,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.lv, Matrix.one_mulVec, Matrix.one_mulVec]
  have hm : PolarizedQuotient.mk Γ D = PolarizedQuotient.mk Γ C := by
    apply (mk_eq_iff _ _ _).mpr
    refine ⟨e.comp f.reverse, hh, fun p => ?_⟩
    change step _ (e.l * V.H y y) p = _
    rw [RationalChange.comp_image, f.reverse_image (V.step_transportedFrame η p).symm]
    exact columnSpace_mul _ _ _
  rw [V.periodStabilizerCount_transport hΓ γ, V.periodStabilizerCount_transport hΓ η,
    card_flagStabilizer_eq hm]
  exact ncard_le_ncard (he _ hC hcv) (finite_flagStabilizer hQ hI C)

omit hQ hI in
private theorem periodStabilizerCount_eq_of_full_count {Λ : Subgroup (RationalChange r)} (hl : Γ ≤ Λ)
    (hq : ∀ e ∈ Λ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hi : ∀ e ∈ Λ, e.integral) {Y : Subvariety X} {x y : X} (h : V.GroupPath Y x y)
    (hc : V.periodStabilizerCount (hΓ.trans hl) x ≤ V.periodStabilizerCount (hΓ.trans hl) y) :
    V.periodStabilizerCount hΓ x = V.periodStabilizerCount hΓ y := by
  obtain ⟨γ, _, hm⟩ := h
  letI := M.pathConnected_points
  let η := PathConnectedSpace.somePath (M.point y) (M.point z)
  let B : polarizedFrames V.weight V.label (V.Q z) :=
    ⟨(V.transportedFrame (γ.trans η)).val, (V.polarized_transportedFrame (γ.trans η)).mem_polarizedFrames⟩
  let C : polarizedFrames V.weight V.label (V.Q z) :=
    ⟨(V.transportedFrame η).val, (V.polarized_transportedFrame η).mem_polarizedFrames⟩
  have hs : flagStabilizer Λ C ≤ flagStabilizer Λ B := by
    intro e he
    obtain ⟨he, ht⟩ := (mem_flagStabilizer_iff_commute (C := C) hq (V.polarized_transportedFrame η)
      (fun _ => rfl) e).mp he
    apply (mem_flagStabilizer_iff_commute (C := B) hq (V.polarized_transportedFrame (γ.trans η))
      (fun _ => rfl) e).mpr
    rw [V.pointGroup_transportedFrame] at ht ⊢
    rw [V.transportChange_trans]
    refine ⟨he, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact ht _ ⟨_, hm hT, (RationalChange.comp_act _ _ _).symm⟩
  rw [V.periodStabilizerCount_transport _ (γ.trans η), V.periodStabilizerCount_transport _ η] at hc ⊢
  have he : flagStabilizer Λ C = flagStabilizer Λ B :=
    SetLike.coe_injective (eq_of_subset_of_ncard_le hs hc (finite_flagStabilizer hq hi B))
  have hh (D : polarizedFrames V.weight V.label (V.Q z)) :
      flagStabilizer Γ D = Γ ⊓ flagStabilizer Λ D :=
    le_antisymm (fun _ hu => ⟨hu.1, hl hu.1, hu.2⟩) (fun _ hu => ⟨hu.1, hu.2.2⟩)
  rw [hh B, hh C, he]

/-- The only algebraicity input concerns the padded tensor square
at one pairing bound in the reference lattice. -/
theorem exists_bound_stabilizer_levels (hs : M.Smooth) :
    ∃ K : ℕ, (V.boundedOrbits 2 1 K).Finite →
      (∀ A ∈ V.boundedOrbits 2 1 K, IsClosed A) →
      ∀ l : ℕ, IsClosed {x | l ≤ V.periodStabilizerCount hΓ x} := by
  letI := M.noetherian
  obtain ⟨Λ, hl, he⟩ := V.exists_largest_isometry_group hQ hI
  have hq := fun e (h : e ∈ Λ) => ((he e).mp h).2
  have hi := fun e (h : e ∈ Λ) => ((he e).mp h).1
  obtain ⟨K, hK⟩ := V.exists_stabilizer_orbit (hΓ.trans hl) hq hi (fun e h h' => (he e).mpr ⟨h, h'⟩)
  refine ⟨K, fun hf hc l => ?_⟩
  let S := {x | l ≤ V.periodStabilizerCount hΓ x}
  let F := ⋃ A ∈ V.boundedOrbits 2 1 K, maximalMembers (inside A)
  have hF : F.Finite := hf.biUnion fun A hA => finite_maximalMembers_inside (hc A hA)
  have hh : S = ⋃ Y ∈ F ∩ inside S, (Y : Set X) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨A, hA, hxa, hb⟩ := hK x
      let Z : Subvariety X := ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
      obtain ⟨Y, hy, hle⟩ := exists_maximal_inside (Z := Z) (hc A hA)
        (closure_minimal (singleton_subset_iff.mpr hxa) (hc A hA))
      have hxy := hle (subset_closure (mem_singleton x))
      refine mem_iUnion₂.mpr ⟨Y, ⟨mem_iUnion₂.mpr ⟨A, hA, hy⟩, ?_⟩, hxy⟩
      obtain ⟨y, hy', hm⟩ := (V.group_isGreatest Y).1
      have ht := V.periodStabilizerCount_eq_of_full_count hΓ hl hq hi
        (V.groupPath_to_maximal_smooth hs hxy hy' hm) (hb y (hy.1 hy'))
      exact fun _ hu => (hx.trans ht.le).trans (V.periodStabilizerCount_le_of_max hΓ hQ hI hs hy' hm hu)
    · intro x hx
      obtain ⟨Y, hy, hx⟩ := mem_iUnion₂.mp hx
      exact hy.2 hx
  change IsClosed S
  rw [hh]
  exact (hF.subset inter_subset_left).isClosed_biUnion fun Y _ => Y.isClosed

theorem isClosed_periodStabilizerCount_of_components (hs : M.Smooth)
    (hc : (V.tensorVariation 2 1).HasBoundedComponents) (l : ℕ) :
    IsClosed {x | l ≤ V.periodStabilizerCount hΓ x} := by
  obtain ⟨K, hK⟩ := V.exists_bound_stabilizer_levels hΓ hQ hI hs
  exact hK (V.finite_boundedOrbits hc K) (fun _ ha => V.isClosed_of_boundedOrbits hc ha) l

theorem bounded_periodStabilizerCount_of_components
    (hc : (V.tensorVariation 2 1).HasBoundedComponents) :
    ∃ N : ℕ, ∀ x, V.periodStabilizerCount hΓ x ≤ N := by
  obtain ⟨Λ, hl, he⟩ := V.exists_largest_isometry_group hQ hI
  have hq := fun e (h : e ∈ Λ) => ((he e).mp h).2
  have hi := fun e (h : e ∈ Λ) => ((he e).mp h).1
  obtain ⟨K, hK⟩ := V.exists_stabilizer_orbit (hΓ.trans hl) hq hi (fun e h h' => (he e).mpr ⟨h, h'⟩)
  let f := V.periodStabilizerCount (hΓ.trans hl)
  have hf : (range f).Finite := by
    apply ((V.finite_boundedOrbits hc K).image (fun A => sInf (f '' A))).subset
    rintro _ ⟨x, rfl⟩
    obtain ⟨A, hA, hx, hh⟩ := hK x
    refine ⟨A, hA, le_antisymm (Nat.sInf_le ⟨x, hx, rfl⟩) ?_⟩
    obtain ⟨y, hy, heq⟩ := Nat.sInf_mem (show (f '' A).Nonempty from ⟨_, x, hx, rfl⟩)
    exact (hh y hy).trans_eq heq
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨N, fun x => le_trans ?_ (hN (mem_range_self x))⟩
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  unfold f
  rw [V.periodStabilizerCount_transport hΓ γ, V.periodStabilizerCount_transport (hΓ.trans hl) γ]
  exact ncard_le_ncard (fun e h => ⟨hl h.1, h.2⟩) (finite_flagStabilizer hq hi _)

end Variation
end ZilberPink.Coordinates
