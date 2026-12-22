import ZilberPink.OrbitLoss.Filtration
import ZilberPink.BKUAnchorSimpleComponent

/-!
# Monodromy level and change of base point

To test the level, transport a rational subspace by a rational change
of marking. The real correction aligning the Hodge flags need not be
rational. It normalizes the subspace by infinitesimal stability.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Matrix
noncomputable section
variable {B : ModelObj} {r : ℕ} {k : ℤ}

/-- Every nonzero rational subspace of the monodromy Lie algebra
stable under the generic Lie algebra has an adjoint index below -k. -/
def MonodromyLevelAbove (V : Variation B.M r) (x : B.X) (k : ℤ) : Prop :=
  ∀ J : Submodule ℂ (Mat r), RationalSpace J → J ≤ lieSpace (V.rational_algebraicMonodromy x) →
    (∀ A ∈ lieSpace (V.rational_genericGroup B.smooth x), ∀ T ∈ J, A * T - T * A ∈ J) →
    J ≤ filtrationSpace V.label (V.H x x) k → J = ⊥

abbrev MonodromyLevelAboveTwo (V : Variation B.M r) (x : B.X) := MonodromyLevelAbove V x 2

theorem filtrationSpace_eq_of_steps {a : Fin r → ℤ} {F D : Mat r} (hF : F.det ≠ 0) (hD : D.det ≠ 0)
    (he : ∀ p, step a F p = step a D p) (k : ℤ) : filtrationSpace a F k = filtrationSpace a D k := by
  have eq (S : Mat r) (hs : S.det ≠ 0) (X : Mat r) :
      X ∈ filtrationSpace a S k ↔ X ∈ endFiltration a S (-k) := by
    rw [mem_endFiltration_iff hs]
    exact ⟨fun h i j hij => h i j (by omega), fun h i j hij => h i j (by omega)⟩
  ext X
  rw [eq F hF, eq D hD]
  simp only [endFiltration, he]

private theorem normalizes_of_stable {G : Set (Mat r)} (hG : RationalGroup G)
    {J : Submodule ℂ (Mat r)} (hJ : RationalSpace J)
    (hs : ∀ A ∈ lieSpace hG, ∀ T ∈ J, A * T - T * A ∈ J) :
    realIdentityGroup G ⊆ normalizer J := by
  have hi := (hG.component_subset_iff_lie (rational_normalizer hJ)).mpr
    (fun _ hx => lie_normalizer_iff.mpr (hs _ hx))
  rintro T ⟨γ, hγ⟩
  apply connectedComponentIn_subset _ _ (hi ?_)
  exact (isPreconnected_range γ.continuous).subset_connectedComponentIn
    ⟨0, γ.source⟩ (range_subset_iff.mpr (fun t => (hγ t).1)) ⟨1, γ.target⟩

theorem MonodromyLevelAbove.at_point {V : Variation B.M r} {z : B.X}
    (h : MonodromyLevelAbove (B := B) V z k) (x : B.X) : MonodromyLevelAbove V x k := by
  intro J hJ hj hs hw
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point z) (B.M.point x)
  let e := V.transportChange γ
  let K := J.comap (sandwich e.l e.v)
  have hk : RationalSpace K := by
    intro σ A hA
    have he := hJ σ (e.act A) hA
    change e.l * A.map σ * e.v ∈ J
    simpa only [RationalChange.act, Matrix.map_mul, e.map_l_aut,
      show e.v.map σ = e.v from e.reverse.map_l_aut σ] using he
  have hm : K ≤ lieSpace (V.rational_algebraicMonodromy z) := by
    intro A hA
    have ht := V.transport_maps_algebraicMonodromy γ.symm
    rw [V.transportChange_symm] at ht
    have he : e.reverse.act (e.act A) ∈ lieSpace (V.rational_algebraicMonodromy z) :=
      e.reverse.maps_lie ht (hj hA)
    rwa [e.reverse_act] at he
  have hb : ∀ A ∈ lieSpace (V.rational_genericGroup B.smooth z), ∀ T ∈ K, A * T - T * A ∈ K := by
    intro A hA T hT
    change sandwich e.l e.v (A * T - T * A) ∈ J
    rw [map_sub]
    change e.act (A * T) - e.act (T * A) ∈ J
    rw [e.act_mul, e.act_mul]
    exact hs _ (e.maps_lie (V.transport_maps_genericGroup γ) hA) _ hT
  have hf : K ≤ filtrationSpace V.label (V.H z z) k := by
    obtain ⟨hd, T, ht, he⟩ := V.transportedFrame_mem_hodgeDomain B.smooth γ
    have hT := normalizes_of_stable (V.rational_genericGroup B.smooth x) hJ hs ht
    have hu := isUnit_iff_ne_zero.mpr hT.1
    have hd' : (T * V.H x x).det ≠ 0 := by
      rw [det_mul]
      exact mul_ne_zero hT.1 (V.polarized x x (V.covers x)).basis
    have eq : filtrationSpace V.label (e.l * V.H z z) k = filtrationSpace V.label (T * V.H x x) k :=
      filtrationSpace_eq_of_steps hd hd' he k
    intro A hA
    have ha := (inv_mem_normalizer hT).2 (e.act A) hA
    rw [T.nonsing_inv_nonsing_inv hu] at ha
    have hx : e.act A ∈ filtrationSpace V.label (e.l * V.H z z) k := by
      rw [eq]
      intro i j hij
      simpa only [Matrix.mul_inv_rev, mul_assoc] using hw ha i j hij
    have hv (R : Mat r) : e.v * (e.l * R) = R := by rw [← mul_assoc, e.vl, one_mul]
    intro i j hij
    simpa only [Matrix.mul_inv_rev, Matrix.inv_eq_right_inv e.lv, RationalChange.act, mul_assoc, hv]
      using hx i j hij
  have hk' := h K hk hm hb hf
  refine bot_unique fun A hA => ?_
  have ha : e.reverse.act A ∈ K := by
    change e.act (e.reverse.act A) ∈ J
    rwa [e.act_reverse]
  have hz : e.reverse.act A = 0 := hk'.le ha
  change A = 0
  rw [← e.act_reverse A, hz]
  exact map_zero (sandwich e.l e.v)

theorem MonodromyLevelAboveTwo.at_point {V : Variation B.M r} {z : B.X}
    (h : MonodromyLevelAboveTwo (B := B) V z) (x : B.X) : MonodromyLevelAboveTwo V x :=
  MonodromyLevelAbove.at_point h x

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Testing the monodromy level on rationally simple ideals

Every nonzero rational ideal contains a minimal nonzero rational
ideal. Semisimplicity makes this ideal rationally simple, since
its Killing complement commutes with it. The fixed part of the
generic Lie algebra also commutes with monodromy. Thus testing
these simple ideals suffices, without a neatness assumption.
-/

namespace ZilberPink.Coordinates.OrbitLoss

noncomputable section
variable {r : ℕ} {H J : Submodule ℂ (Mat r)}

private theorem ideal_trans (L : LieSubalgebra ℂ (Mat r)) [LieAlgebra.IsSemisimple ℂ L]
    (hh : H ≤ L.toSubmodule) (hi : ∀ A ∈ L.toSubmodule, ∀ T ∈ H, A * T - T * A ∈ H)
    (hj : J ≤ H) (hk : ∀ A ∈ H, ∀ T ∈ J, A * T - T * A ∈ J) :
    ∀ A ∈ L.toSubmodule, ∀ T ∈ J, A * T - T * A ∈ J := by
  let I : LieIdeal ℂ L :=
    { toSubmodule := H.comap L.toSubmodule.subtype
      lie_mem := fun {a b} hb => hi a.val a.property b.val hb }
  intro A hA T hT
  let a : L := ⟨A, hA⟩
  let t : L := ⟨T, hh (hj hT)⟩
  have ha : a ∈ I.toSubmodule ⊔ I.killingCompl.toSubmodule := by
    rw [(LieSubmodule.isCompl_toSubmodule.mpr I.isCompl_killingCompl).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨b, hb, c, hc, he⟩ := Submodule.mem_sup.mp ha
  have hz : ⁅c, t⁆ ∈ I ⊓ I.killingCompl := by
    refine ⟨I.lie_mem (show t ∈ I from hj hT), ?_⟩
    rw [← lie_skew]
    exact I.killingCompl.neg_mem (I.killingCompl.lie_mem hc)
  rw [I.isCompl_killingCompl.inf_eq_bot, LieSubmodule.mem_bot] at hz
  change (⁅a, t⁆ : L).val ∈ J
  rw [← he, add_lie, hz, add_zero]
  exact hk b.val hb T hT

variable {B : ModelObj} (V : Variation B.M r) (x : B.X)
local notation "M" => lieSpace (V.rational_algebraicMonodromy x)

theorem monodromy_ideal_stable (hj : J ≤ M)
    (hi : ∀ A ∈ M, ∀ T ∈ J, A * T - T * A ∈ J) :
    ∀ A ∈ lieSpace (V.rational_genericGroup B.smooth x), ∀ T ∈ J, A * T - T * A ∈ J := by
  obtain ⟨D⟩ := V.exists_monodromySplit B.smooth x (B.M.fixedPart B.smooth)
  intro A ha T ht
  obtain ⟨U, hu, W, hw, rfl⟩ := D.decompose ha
  rw [add_mul, mul_add, (D.commute (hj ht) hw).eq, add_sub_add_right_eq_sub]
  exact hi U hu T ht

/-- The test uses all nonzero rationally simple ideals of the
monodromy Lie algebra, with no simplicity condition over ℂ. -/
theorem monodromyLevelAbove_iff_simple (k : ℤ) :
    MonodromyLevelAbove (B := B) V x k ↔
      ∀ J : Submodule ℂ (Mat r), RationalSpace J → J ≤ M →
        (∀ A ∈ M, ∀ T ∈ J, A * T - T * A ∈ J) →
        J ≠ ⊥ → NoProperRationalIdeal J → ¬ J ≤ filtrationSpace V.label (V.H x x) k := by
  constructor
  · intro h J hr hj hi hn _ hf
    exact hn (h J hr hj (monodromy_ideal_stable V x hj hi) hf)
  intro h J hr hj hi hf
  by_contra hn
  let S := {K : Submodule ℂ (Mat r) | K ≤ J ∧ K ≠ ⊥ ∧ RationalSpace K ∧
    ∀ A ∈ M, ∀ T ∈ K, A * T - T * A ∈ K}
  have hJ : J ∈ S := ⟨le_rfl, hn, hr, fun A ha => hi A (V.lie_algebraicMonodromy_le B.smooth x ha)⟩
  obtain ⟨K, ⟨hK, hn', hr', hi'⟩, hm⟩ := wellFounded_lt.has_min S ⟨J, hJ⟩
  refine h K hr' (hK.trans hj) hi' hn' ?_ (hK.trans hf)
  intro I hrat hIK hid
  rcases hIK.eq_or_lt with he | hlt
  · exact Or.inr he
  left
  by_contra hI
  letI := V.isSemisimple_monodromyLie B.smooth x
  exact hm I ⟨hIK.trans hK, hI, hrat, ideal_trans (V.monodromyLie x) (hK.trans hj) hi' hIK hid⟩ hlt

end
end ZilberPink.Coordinates.OrbitLoss
