import ZilberPink.HodgeHeight.Discriminant

/-!
# The projector onto the integral Hodge classes of End(End(V))

The difference between the identity and the projector is in the span
of the differences g − 1. This characterizes the projector independently
of the polarization.
-/

namespace ZilberPink.Coordinates.HodgeCommutant
open Matrix EndHodge GradingProjector Set
noncomputable section
variable {r : ℕ} {G : Set (Mat r)} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

private def differences (G : Set (Mat r)) := Submodule.span ℂ ((fun T => T - 1) '' G)

private theorem diff_mem {T : Mat r} (hT : T ∈ G) : T - 1 ∈ differences G :=
  Submodule.subset_span ⟨T, hT, rfl⟩

private theorem diff_stable (hG : RationalGroup G) {A D : Mat r} (ha : A ∈ G) (hd : D ∈ G) :
    differences G ≤ (differences G).comap (sandwich A D) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨T, hT, rfl⟩
  change A*(T-1)*D ∈ differences G
  rw [mul_sub, mul_one, sub_mul, ←sub_sub_sub_cancel_right (A*T*D) (A*D) 1]
  exact (differences G).sub_mem (diff_mem (hG.mul_mem _ (hG.mul_mem _ ha _ hT) _ hd))
    (diff_mem (hG.mul_mem _ ha _ hd))

private theorem diff_rational (hG : RationalGroup G) : RationalSpace (differences G) := by
  intro σ X hX
  induction hX using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨T, hT, rfl⟩ := h
    rw [Matrix.map_sub σ (map_sub σ), Matrix.map_one σ σ.map_zero σ.map_one]
    exact diff_mem (hG.map_mem σ hT)
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [Matrix.map_add σ (map_add σ)]
    exact (differences G).add_mem hx hy
  | smul c X _ hx =>
    rw [show (c • X).map σ = σ c • X.map σ from Matrix.ext fun i j => map_mul σ c (X i j)]
    exact (differences G).smul_mem _ hx

/-- A map preserving a subspace commutes with its orthogonal projector
if the adjoint map preserves the subspace too. -/
private theorem commute_proj {U : Submodule ℂ (Vec r)} (P : Projector Q U)
    (hQ : IsUnit (Q.map (algebraMap ℚ ℂ)).det) (A D : Mat r)
    (hadj : Q.map (algebraMap ℚ ℂ)*A = D.transpose*Q.map (algebraMap ℚ ℂ))
    (ha : MapsTo A.mulVec U U) (hd : MapsTo D.mulVec U U) : P.val*A = A*P.val := by
  have hm (T : Mat r) (hT : MapsTo T.mulVec U U) : P.val*T*P.val = T*P.val := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    simp only [←mulVec_mulVec, P.fixes _ (hT (P.lands x))]
  let N := Q.map (algebraMap ℚ ℂ)
  have hp : N * P.val = P.val.transpose * N := P.adj
  change N * A = D.transpose * N at hadj
  apply ((isUnit_iff_isUnit_det N).mpr hQ).mul_left_cancel
  rw [←hm A ha]
  simp only [←mul_assoc N, hp, mul_assoc, hadj]
  simp only [←mul_assoc, ←transpose_mul, hm D hd]

private theorem inverse_adj (h : Polarized 0 a Q B) {A : Mat r} (ha : A ∈ pointGroup 0 a B) :
    Q.map (algebraMap ℚ ℂ)*A = A⁻¹.transpose*Q.map (algebraMap ℚ ℂ) := by
  obtain ⟨hu, he⟩ := h.pointGroup_le_isometries rfl ha
  nth_rw 2 [←he]
  rw [←mul_assoc, ←mul_assoc, ←transpose_mul, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
    transpose_one, one_mul]

/-- Project the identity orthogonally onto the space of differences. The
remainder S has rational, group-fixed columns, so P S = S. As P kills
every difference, P S = P as well. -/
private theorem fixed_projection (h : Polarized 0 a Q B) {U : Submodule ℂ (Vec r)}
    (P : Projector Q U) (hf : ∀ T ∈ pointGroup 0 a B, ∀ x ∈ U, T.mulVec x = x)
    (hu : ∀ x, Tensor.IntegralVec x → (∀ T ∈ pointGroup 0 a B, T.mulVec x = x) → x ∈ U) :
    1-P.val ∈ differences (pointGroup 0 a B) ∧
      ∀ T ∈ pointGroup 0 a B, T*P.val = P.val ∧ P.val*T = P.val := by
  let G := pointGroup 0 a B
  let hG := rational_pointGroup 0 a B h.basis
  have fixedP (T : Mat r) (ht : T ∈ G) : T*P.val = P.val ∧ P.val*T = P.val := by
    have hm : T*P.val = P.val := Matrix.ext_iff_mulVec.mpr fun x => by rw [←mulVec_mulVec, hf T ht _ (P.lands x)]
    have hs (A) (ha : A ∈ G) : MapsTo A.mulVec U U := fun _ hx => (hf _ ha _ hx).symm ▸ hx
    exact ⟨hm, (commute_proj P h.form_unit T T⁻¹ (inverse_adj h ht) (hs T ht) (hs _ (hG.inv_mem ht))).trans hm⟩
  refine ⟨?_, fixedP⟩
  let I := differences G
  have stable (T D : Mat r) (ht : T ∈ G) (hd : D ∈ G) :
      MapsTo (pair T D).mulVec (subspace I) (subspace I) := by
    intro v hv
    change unpack ((pair T D).mulVec v) ∈ I
    rw [unpack_mulVec]
    exact diff_stable hG ht hd hv
  obtain ⟨K, _⟩ := exists_projector (polarized h) (subspace I) (fun σ v hv => diff_rational hG σ (unpack v) hv)
    (by
      intro z hz
      rw [←action_torusOperator 0 a h.basis hz]
      have ht := torus_le_pointGroup 0 a B (torusOperator_mem 0 a B h.basis hz)
      exact stable _ _ ht (hG.inv_mem ht))
  let π := (unpackEquiv r).toLinearMap.comp (K.val.mulVecLin.comp (unpackEquiv r).symm.toLinearMap)
  have hπ : π 1 ∈ I := K.lands (pack 1)
  let S := 1 - π 1
  have hS (T : Mat r) (ht : T ∈ G) : T*S = S := by
    have hd : (form Q).map (algebraMap ℚ ℂ)*pair T 1 = (pair T⁻¹ 1).transpose*(form Q).map (algebraMap ℚ ℂ) := by
      rw [form_map h.nondegenerate, action, pair_transpose, EndHodge.pair_mul, EndHodge.pair_mul, transpose_one, mul_one, one_mul,
        inverse_adj h ht]
    have hc := commute_proj K (polarized h).form_unit _ _ hd
      (stable _ _ ht hG.one_mem) (stable _ _ (hG.inv_mem ht) hG.one_mem)
    have he : π T = T*π 1 := by
      have hp : pack T = (pair T 1).mulVec (pack (1 : Mat r)) := by
        apply (unpackEquiv r).injective
        change unpack (pack T) = unpack ((pair T 1).mulVec (pack (1 : Mat r)))
        simp only [unpack_mulVec, unpack_pack, mul_one]
      change unpack (K.val.mulVec (pack T)) = _
      rw [hp, mulVec_mulVec, hc, ←mulVec_mulVec, unpack_mulVec, mul_one]
      rfl
    have hh : π (T-1) = T-1 := by
      change unpack (K.val.mulVec (pack (T-1))) = _
      rw [K.fixes _ (by rw [mem_subspace, unpack_pack]; exact diff_mem ht), unpack_pack]
    rw [map_sub, he] at hh
    unfold S
    rw [mul_sub, mul_one]
    exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using (sub_eq_sub_iff_add_eq_add.mp hh).symm)
  have hrat (σ : ℂ ≃+* ℂ) : S.map σ = S := by
    have hI : (1 : Mat r).map σ = 1 := Matrix.map_one _ σ.map_zero σ.map_one
    have hv : σ ∘ pack (1 : Mat r) = pack (1 : Mat r) := congrArg pack hI
    unfold S
    rw [Matrix.map_sub σ (map_sub σ), hI]
    congr 1
    have he : σ ∘ K.val.mulVec (pack (1 : Mat r)) = K.val.mulVec (pack (1 : Mat r)) := by
      have hm : σ ∘ K.val.mulVec (pack (1 : Mat r)) = (K.val.map σ).mulVec (σ ∘ pack (1 : Mat r)) :=
        funext (σ.toRingHom.map_mulVec _ _)
      rwa [K.rational σ, hv] at hm
    exact congrArg unpack he
  obtain ⟨c, hc, hc'⟩ := FixedSpan.clear (v:=S) (fun i j => rational_of_fixed (fun σ => congrFun (congrFun (hrat σ) i) j))
  have he : P.val*S = S := by
    ext i j
    have hj : c • S.col j ∈ U := hu _ (fun k => hc' k j) (by
      intro T ht
      rw [mulVec_smul, show T.mulVec (S.col j) = (T*S).col j from rfl, hS T ht])
    exact congrFun (P.fixes _ ((U.smul_mem_iff hc).mp hj)) i
  have hk : I ≤ (sandwich P.val 1).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T, ht, rfl⟩
    change P.val*(T-1)*1 = 0
    rw [mul_one, mul_sub, mul_one, (fixedP T ht).2, sub_self]
  have hv : P.val * π 1 * 1 = 0 := hk hπ
  rw [mul_one] at hv
  rw [show S = 1 - π 1 from rfl, mul_sub, mul_one, hv, sub_zero] at he
  rwa [he, sub_sub_cancel]

variable {w w' : ℤ} {a' : Fin r → ℤ} {Q' : Matrix (Fin r) (Fin r) ℚ} {B' : Mat r}
local notation "D" => fun T : Mat r => action (action T)
local notation "G₁" => pointGroup w a B
local notation "G₂" => pointGroup w' a' B'
local notation "H" => Submodule.span ℂ (pack '' integralCommutant G₁)

private theorem commutant_projection (hB : Polarized w a Q B) (P : Projector (form (form Q)) H) :
    1-P.val ∈ differences (D '' G₁) ∧ ∀ T ∈ D '' G₁, T*P.val = P.val ∧ P.val*T = P.val := by
  have hg : D '' G₁ = pointGroup 0 (label (label a)) (action (action B)) := by
    rw [←image_pointGroup 0 _ (action_det_ne hB.basis), ←image_pointGroup w a hB.basis, image_image]
  rw [hg]
  have hb := polarized (polarized hB)
  apply fixed_projection hb P
  · intro T ht x hx
    obtain ⟨A, hA, rfl⟩ := hg.ge ht
    induction hx using Submodule.span_induction with
    | zero => exact mulVec_zero _
    | smul c _ _ he => rw [mulVec_smul, he]
    | add _ _ _ _ he hf => rw [mulVec_add, he, hf]
    | mem _ hx =>
      obtain ⟨Y, hy, rfl⟩ := hx
      exact fixed (rational_pointGroup w a B hB.basis) hy hA
  intro x hx hf
  refine Submodule.subset_span ⟨unpack x, (mem_commutant_iff_hodge hB _).mpr ⟨fun i j => hx _, ?_⟩, pack_unpack _⟩
  rw [pack_unpack, weightZero_piece_iff hb.basis]
  simp only [zpow_zero, one_smul]
  exact fun z hz => hf _ (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hb.basis hz))

/-- The projector belongs to the span of the double conjugation actions. -/
theorem projector_mem_span (hB : Polarized w a Q B) (P : Projector (form (form Q)) H) :
    P.val ∈ Submodule.span ℂ (D '' G₁) := by
  let S := Submodule.span ℂ (D '' G₁)
  have hi : 1 ∈ S := Submodule.subset_span ⟨1, (rational_pointGroup w a B hB.basis).one_mem, by simp⟩
  have h : differences (D '' G₁) ≤ S := Submodule.span_le.mpr (by
    rintro _ ⟨T, ht, rfl⟩
    exact S.sub_mem (Submodule.subset_span ht) hi)
  simpa only [sub_sub_cancel] using S.sub_mem hi (h (commutant_projection hB P).1)

/-- Conjugation of their double actions carries the projector even when the
change of coordinates does not preserve the polarizations or lattices. -/
theorem projector_transport (hB : Polarized w a Q B) (hB' : Polarized w' a' Q' B')
    (P : Projector (form (form Q)) H)
    (P' : Projector (form (form Q')) (Submodule.span ℂ (pack '' integralCommutant G₂)))
    (u : RationalChange (r*r*(r*r))) (hg : u.act '' (D '' G₁) = D '' G₂) :
    u.act P.val = P'.val := by
  obtain ⟨hp, hf⟩ := commutant_projection hB P
  obtain ⟨hp', hf'⟩ := commutant_projection hB' P'
  let M := u.act P.val
  have hl : differences (D '' G₂) ≤ (sandwich M 1).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T, hT, rfl⟩
    obtain ⟨A, ha, rfl⟩ := hg.ge hT
    change u.act P.val * (u.act A - 1) * 1 = 0
    rw [mul_one, mul_sub, mul_one, ←u.act_mul, (hf A ha).2, sub_self]
  have hr : differences (D '' G₁) ≤ (sandwich u.l (u.v * P'.val)).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨T, hT, rfl⟩
    change u.l*(T-1)*(u.v*P'.val) = 0
    rw [←Matrix.mul_assoc, mul_sub, mul_one, sub_mul, u.lv, sub_mul, one_mul]
    exact sub_eq_zero.mpr (hf' _ (hg.le ⟨T, hT, rfl⟩)).1
  have h₁ : M*(1-P'.val)*1 = 0 := hl hp'
  have h₂ : u.l*(1-P.val)*(u.v*P'.val) = 0 := hr hp
  rw [mul_one, mul_sub, mul_one, sub_eq_zero] at h₁
  rw [←Matrix.mul_assoc, mul_sub, mul_one, sub_mul, u.lv, sub_mul, one_mul, sub_eq_zero] at h₂
  exact h₁.trans h₂.symm

end
end ZilberPink.Coordinates.HodgeCommutant
