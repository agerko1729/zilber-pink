import ZilberPink.OrbitLoss.Filtration
import ZilberPink.CorrespondencePointFilter
import ZilberPink.StalkVariationRanks
import ZilberPink.SheafHodgeInverse

/-!
# Horizontal decomposition under Hodge representations

On the generic Lie algebra the differential intertwines the two
adjoint torus actions. Interpolation at the same torus parameters
selects the indices below a given bound on both sides.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Matrix
open scoped Matrix.Norms.Elementwise
noncomputable section
variable {r s : ℕ}

private theorem filtered_strict {a : Fin r → ℤ} {b : Fin s → ℤ}
    {A : Mat r} {B : Mat s} {w v : ℤ} (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    {G : Set (Mat r)} (g : RationalGroup G) (hg : hodgeTorus w a A ⊆ G)
    (L : Mat r →ₗ[ℂ] Mat s)
    (hd : ∀ X ∈ lieSpace g, ∀ z : ℂ, z ≠ 0 →
      L (adjointAction w a A z X) = adjointAction v b B z (L X)) (k : ℤ) :
    Filtered.Strict L (filtrationSpace a A k) (filtrationSpace b B k) (lieSpace g) := by
  let e := Fin.append a b
  obtain ⟨J⟩ := exists_weights (Fin.append (fun i => e i + k) e)
  let c := fun l => J.c l * (J.z l / star (J.z l)) ^ k
  have hcut (i j : Fin (r + s)) : ∑ l, c l * (J.z l / star (J.z l)) ^ (e i - e j) =
      if e i + k < e j then 1 else 0 := by
    have h := J.cutoff (Fin.castAdd (r + s) i) (Fin.natAdd (r + s) j)
    simp only [Fin.append_left, Fin.append_right] at h
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hz : J.z l / star (J.z l) ≠ 0 := div_ne_zero (J.valid l) (by simpa using J.valid l)
    rw [show e i + k - e j = k + (e i - e j) by omega, zpow_add₀ hz, ← mul_assoc]
  let S := fun X => ∑ l, c l • adjointAction w a A (J.z l) X
  let T := fun X => ∑ l, c l • adjointAction v b B (J.z l) X
  have hS (X) (i j) : sandwich A⁻¹ A (S X) i j =
      if a i + k < a j then sandwich A⁻¹ A X i j else 0 := by
    have ht := hcut (Fin.castAdd s i) (Fin.castAdd s j)
    simp only [e, Fin.append_left] at ht
    simp only [S, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, adjoint_entry w a A (isUnit_iff_ne_zero.mpr ha) (J.valid _),
      ← mul_assoc, ← Finset.sum_mul, ht, ite_mul, one_mul, zero_mul]
  have hT (X) (i j) : sandwich B⁻¹ B (T X) i j =
      if b i + k < b j then sandwich B⁻¹ B X i j else 0 := by
    have ht := hcut (Fin.natAdd r i) (Fin.natAdd r j)
    simp only [e, Fin.append_right] at ht
    simp only [T, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, adjoint_entry v b B (isUnit_iff_ne_zero.mpr hb) (J.valid _),
      ← mul_assoc, ← Finset.sum_mul, ht, ite_mul, one_mul, zero_mul]
  have hs (X) (hx : X ∈ lieSpace g) : S X ∈ lieSpace g := by
    refine Submodule.sum_mem _ fun i _ => (lieSpace g).smul_mem _ ?_
    exact g.sandwich_lie (hg (torusOperator_mem _ _ _ ha (J.valid i)))
      (hg (torusOperator_mem _ _ _ ha (inv_ne_zero (J.valid i))))
      (adjoint_one w a A (isUnit_iff_ne_zero.mpr ha) (J.valid i)) hx
  have he (X) (hx : X ∈ lieSpace g) : L (S X) = T (L X) := by
    simp only [S, T, map_sum, map_smul, hd X hx _ (J.valid _)]
  apply le_antisymm
  · rintro _ ⟨X, ⟨hx, hf⟩, rfl⟩
    have hz : S X = 0 := by
      apply sandwich_inj (isUnit_iff_ne_zero.mpr ha)
      ext i j
      rw [hS, map_zero, Matrix.zero_apply]
      exact ite_eq_right_iff.mpr (hf i j)
    refine ⟨⟨X, hx, rfl⟩, fun i j hij => ?_⟩
    have ht := hT (L X) i j
    rw [if_pos hij, ← he X hx, hz, map_zero, map_zero, Matrix.zero_apply] at ht
    exact ht.symm
  rintro _ ⟨⟨X, hx, rfl⟩, hf⟩
  have hz : T (L X) = 0 := by
    apply sandwich_inj (isUnit_iff_ne_zero.mpr hb)
    ext i j
    rw [hT, map_zero, Matrix.zero_apply]
    exact ite_eq_right_iff.mpr (hf i j)
  refine ⟨X - S X, ⟨(lieSpace g).sub_mem hx (hs X hx), fun i j hij => ?_⟩, ?_⟩
  · change sandwich A⁻¹ A (X - S X) i j = 0
    rw [map_sub, Matrix.sub_apply, hS, if_pos hij, sub_self]
  rw [map_sub, he X hx, hz, sub_zero]

variable {B : ModelObj} {V : Variation B.M r} {W : Variation B.M s}

private theorem filtered_surjection (h : V.LocalHodgeRepresentation W) (x : B.X) :
    ∃ L : Mat r →ₗ[ℂ] Mat s,
      (lieSpace (V.rational_genericGroup B.smooth x)).map L = lieSpace (W.rational_genericGroup B.smooth x) ∧
      (V.pointLieSpace x).map L = W.pointLieSpace x ∧
      ∀ k, Filtered.Strict L (filtrationSpace V.label (V.H x x) k)
        (filtrationSpace W.label (W.H x x) k) (lieSpace (V.rational_genericGroup B.smooth x)) := by
  obtain ⟨φ, hn, hr, _, he⟩ := h.generic_surjection B.smooth x
  let g := V.rational_genericGroup B.smooth x
  have h₀ := hn.self
  have ha := (V.polarized x x (V.covers x)).basis
  have hb := (W.polarized x x (W.covers x)).basis
  refine ⟨_, he, h₀.2.2.1.map_lieSpace ha hb h₀.2.2.2,
    filtered_strict (v := W.weight) ha hb g (V.torus_subset_genericGroup x) _ ?_⟩
  exact fun _ hx _ hz => hr.derivative_adjoint g ha (V.torus_subset_genericGroup x) h₀.2.2.2 hx hz

theorem horizontal_representation {x : B.X} (h : V.LocalHodgeRepresentation W)
    (hg : lieSpace (V.rational_genericGroup B.smooth x) ≤
      V.pointLieSpace x ⊔ horizontalSpace V.label (V.H x x)) :
    lieSpace (W.rational_genericGroup B.smooth x) ≤
      W.pointLieSpace x ⊔ horizontalSpace W.label (W.H x x) := by
  obtain ⟨L, he, hp, hs⟩ := filtered_surjection (B := B) h x
  let g := V.rational_genericGroup B.smooth x
  have hle : V.pointLieSpace x ≤ lieSpace g := lieSpace_mono _ g
    (pointGroup_le _ _ _ g (V.torus_subset_genericGroup x))
  rw [← he]
  rintro _ ⟨X, hx, rfl⟩
  obtain ⟨P, hP, T, hT, rfl⟩ := Submodule.mem_sup.mp (hg hx)
  have ht : T ∈ lieSpace g := by
    simpa only [add_sub_cancel_left] using (lieSpace g).sub_mem hx (hle hP)
  rw [map_add, ← hp]
  exact Submodule.add_mem_sup ⟨P, hP, rfl⟩ ((hs 1).le ⟨T, ⟨ht, hT⟩, rfl⟩).2

theorem level_of_representation {k : ℤ} (h : V.LocalHodgeRepresentation W)
    (hv : LevelAtMost (B := B) V k) : LevelAtMost (B := B) W k := by
  let x := Classical.arbitrary B.X
  obtain ⟨L, he, _, hs⟩ := filtered_surjection (B := B) h x
  rw [level_iff_filtration W x k, ← he]
  rintro _ ⟨X, hx, rfl⟩
  have ht := (level_iff_filtration V x k).mp hv hx
  exact ((hs k).le ⟨X, ⟨hx, ht⟩, rfl⟩).2

/-- A representation with no loss of generic orbit dimension has
kernel in filtration step zero. It reflects every nonnegative
bound on adjoint Hodge level. -/
theorem level_iff_of_orbit_eq {k : ℤ} (h : V.LocalHodgeRepresentation W)
    (he : V.data.a (whole B.X) = W.data.a (whole B.X)) (hk : 0 ≤ k) :
    LevelAtMost (B := B) V k ↔ LevelAtMost (B := B) W k := by
  refine ⟨level_of_representation (B := B) h, fun hw => ?_⟩
  let x := Classical.arbitrary B.X
  let G := lieSpace (V.rational_genericGroup B.smooth x)
  let F := filtrationSpace V.label (V.H x x)
  let T := filtrationSpace W.label (W.H x x)
  obtain ⟨L, hL, _, hs⟩ := filtered_surjection (B := B) h x
  have hr : Filtered.rank (F 0) G ≤ Filtered.rank (T 0) (G.map L) := by
    unfold F T G
    rw [hL, filtrationSpace_zero _ (V.polarized x x (V.covers x)).basis,
      filtrationSpace_zero _ (W.polarized x x (W.covers x)).basis,
      ← V.domain_eq_generic_rank (B := B) x, ← W.domain_eq_generic_rank (B := B) x, he]
  have hm : F 0 ≤ F k := fun _ h i j hij => h i j (by omega)
  apply (level_iff_filtration V x k).mpr
  intro X hx
  have hi : L X ∈ G.map L := ⟨X, hx, rfl⟩
  have ht : L X ∈ T k := (level_iff_filtration W x k).mp hw (hL.le hi)
  obtain ⟨Y, ⟨hy, hy'⟩, heq⟩ := (hs k).ge ⟨hi, ht⟩
  have hd : X - Y ∈ F 0 := (hs 0).reflect_of_rank_le hr (G.sub_mem hx hy) (by simp [heq])
  simpa only [sub_add_cancel] using (F k).add_mem (hm hd) hy'

theorem level_toStalk {k : ℤ} (h : LevelAtMost (B := B) V k) :
    LevelAtMost (B := B) (V.toSheaf B.smooth).toStalk.atlas k := by
  let S := V.toSheaf B.smooth
  let D := S.toStalk
  exact level_of_representation (B := B)
    (D.splitting_quotient S.splits_toStalk D.exists_splitting.choose_spec).representation h

end
end ZilberPink.Coordinates.OrbitLoss
