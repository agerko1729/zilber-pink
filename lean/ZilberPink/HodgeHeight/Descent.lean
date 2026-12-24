import ZilberPink.HodgeHeight.Orders
import ZilberPink.BKUAnchorGeneral
import ZilberPink.BKUFieldSpecials

/-!
# Descent from the rank of the integral Hodge endomorphism ring of End(V)

At a drop in orbit dimension the order has strictly larger rank than
at a maximal point. Over the algebraic numbers this gives a test for
descent involving only the ranks of the orders at conjugate points.
-/

namespace ZilberPink.Coordinates

open Set Module
noncomputable section
variable {r : ℕ}

namespace HodgeCommutant

open private commutant_map from ZilberPink.HodgeHeight.Commutant

/-- Integral conjugation identifies the full orders. -/
def orderEquiv {G G' : Set (Mat r)} (e : RationalChange r) (hi : e.integral)
    (he : e.act '' G = G') : order G ≃+* order G' where
  toFun X := ⟨_, commutant_map e hi he.ge X.property⟩
  invFun X := ⟨_, commutant_map e.reverse ⟨hi.2, hi.1⟩
    (fun Y hY => ⟨_, he.le ⟨Y, hY, rfl⟩, e.reverse_act Y⟩) X.property⟩
  left_inv X := Subtype.ext (e.endChange.reverse_act X)
  right_inv X := Subtype.ext (e.endChange.act_reverse X)
  map_add' X Y := Subtype.ext ((sandwich e.endChange.l e.endChange.v).map_add X Y)
  map_mul' X Y := Subtype.ext (e.endChange.act_mul X Y)

theorem finrank_order (G : Set (Mat r)) :
    finrank ℤ (order G) = finrank ℂ (Submodule.span ℂ (integralCommutant G)) := by
  obtain ⟨n, _, Y, hy, hi, hs, ht⟩ := integral_basis G
  let y : Fin n → order G := fun i => ⟨Y i, hy i⟩
  let f := (order G).subtype.toAddMonoidHom.toIntLinearMap
  have hj : LinearIndependent ℤ (f ∘ y) :=
    hi.restrict_scalars (by simpa using (Int.cast_injective (α := ℂ)))
  have hu : ⊤ ≤ Submodule.span ℤ (range y) := by
    intro X _
    have h : f X ∈ Submodule.span ℤ (range (f ∘ y)) := hs X.property
    rw [range_comp, ← Submodule.map_span] at h
    obtain ⟨Z, hZ, he⟩ := h
    exact (show Z = X from Subtype.ext he) ▸ hZ
  have he : Submodule.span ℂ (integralCommutant G) = Submodule.span ℂ (range Y) :=
    le_antisymm (Submodule.span_le.mpr ht) (Submodule.span_mono (range_subset_iff.mpr hy))
  rw [finrank_eq_card_basis (Basis.mk (hj.of_comp f) hu), he, finrank_span_eq_card hi]

end HodgeCommutant

namespace Variation
open HodgeCommutant
variable {B : ModelObj} (V : Variation B.M r) {Y : Subvariety B.X} {x y : B.X}

/-- The order in the native integral marking at the point. -/
abbrev endOrder (x : B.X) := order (V.markedGroup x x)

/-- At maximal points on a single irreducible subvariety, some path in the
subvariety identifies the point groups and their integral orders. -/
theorem endOrder_transport (hx : x ∈ (Y : Set B.X)) (hy : y ∈ (Y : Set B.X))
    (hg : V.dimPointLie x = V.data.g Y) (hg' : V.dimPointLie y = V.data.g Y) :
    ∃ γ : Path (B.M.point x) (B.M.point y), range γ ⊆ B.M.value ⁻¹' (Y : Set B.X) ∧
      (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup y y ∧
      ∃ e : V.endOrder x ≃+* V.endOrder y, ∀ T, (e T).val = (V.transportChange γ).endChange.act T := by
  obtain ⟨γ, hγ, he⟩ := (V.label_eq_iff_path_smooth B.smooth le_rfl hx hy hg hg').mp rfl
  exact ⟨γ, hγ, he, orderEquiv _ (V.transportChange_integral γ) he, fun _ => rfl⟩

/-- A strict drop from the generic orbit dimension forces a strict increase
in the additive rank of the order. The input may be singular at x. -/
theorem endOrder_rank_lt_of_drop (hx : x ∈ (Y : Set B.X)) (hy : y ∈ (Y : Set B.X))
    (hg : V.dimPointLie y = V.data.g Y) (hd : V.pointOrbitRank x < V.data.a Y) :
    finrank ℤ (V.endOrder y) < finrank ℤ (V.endOrder x) := by
  obtain ⟨z, hz, hz', _, hle, hm, _, ha⟩ :=
    V.exists_max_group_near_smooth B.smooth hx (V.covers x) (V.openPatch x x (V.covers x))
  obtain ⟨_, _, _, e, _⟩ := V.endOrder_transport hy hz hg hm
  let f := V.transition (V.covers z) hz'
  let g : order (V.markedGroup x z) ≃+* V.endOrder z :=
    orderEquiv f (V.transition_integral (V.covers z) hz')
      (f.pointGroup_eq (V.compatibility z x z (V.covers z) hz'))
  rw [e.toAddEquiv.toIntLinearEquiv.finrank_eq, ← g.toAddEquiv.toIntLinearEquiv.finrank_eq,
    finrank_order, finrank_order]
  let S := integralCommutant (V.markedGroup x z)
  let T := integralCommutant (V.markedGroup x x)
  have hst : S ⊆ T := fun _ h => ⟨h.1, fun _ ht => h.2 _ (hle ht)⟩
  by_contra hn
  have he : Submodule.span ℂ S = Submodule.span ℂ T :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_mono hst) (le_of_not_gt hn)
  have hl : V.chartLieSpace hz' ≤ space (V.markedGroup x x) := by
    intro X hX A hA
    have h := lie_le (V.markedGroup_rational hz') hX
    exact (Arithmetic.commutes_on_span _ (s:=S) (fun _ hU => (h _ hU).symm)
      (he.symm ▸ Submodule.subset_span hA)).symm
  exact hd.not_ge (ha ▸ (Filtered.rank_mono _ hl).trans_eq (rank_eq (V.polarized x x (V.covers x))))

variable (hb : B.M.StableOverAlgebraics)

/-- Assuming all special subvarieties descend, a path inside the arithmetic
envelope identifies the orders at points conjugate over the algebraic numbers.
The path need not be canonical or compatible with composition. -/
theorem conjugate_endOrder (hv : V.ArithmeticSpecials) (σ : ArithmeticAut) (x : B.X) :
    let y := hb.act σ x
    V.endDiscriminant x = V.endDiscriminant y ∧
    ∃ γ : Path (B.M.point x) (B.M.point y), range γ ⊆ B.M.value ⁻¹' (hb.envelope (point x) : Set B.X) ∧
      (V.transportChange γ).act '' V.markedGroup x x = V.markedGroup y y ∧
      ∃ e : V.endOrder x ≃+* V.endOrder y, ∀ T, (e T).val = (V.transportChange γ).endChange.act T := by
  have he := (arithmeticSpecials_iff_point_envelope hb).mp hv
  have hle (τ : ArithmeticAut) (t : B.X) : V.pointOrbitRank (hb.act τ t) ≤ V.pointOrbitRank t := by
    rw [he t]
    exact (V.domain_isGreatest _).2 ⟨_, hb.mapsTo_envelope _ τ (hb.le_envelope _ (mem_singleton t)), rfl⟩
  have hr := le_antisymm (hle σ x) (by simpa using hle σ.symm (hb.act σ x))
  have hx := hb.le_envelope (point x) (mem_singleton x)
  have hy := hb.mapsTo_envelope (point x) σ hx
  have hg := V.group_of_max_orbit_smooth B.smooth hx (he x)
  have hg' := V.group_of_max_orbit_smooth B.smooth hy (hr.trans (he x))
  exact ⟨V.endDiscriminant_eq hx hy hg hg', V.endOrder_transport hx hy hg hg'⟩

/-- Descent is equivalent to a one-sided rank comparison at orbit drops.
No rational transport of Hodge classes is assumed. -/
theorem arithmeticSpecials_iff_orderRank :
    V.ArithmeticSpecials ↔ ∀ (σ : ArithmeticAut) x, V.pointOrbitRank x < V.data.a (whole B.X) →
      finrank ℤ (V.endOrder x) ≤ finrank ℤ (V.endOrder (hb.act σ x)) := by
  constructor
  · intro h σ x _
    obtain ⟨_, _, _, _, e, _⟩ := V.conjugate_endOrder hb h σ x
    exact e.toAddEquiv.toIntLinearEquiv.finrank_eq.le
  intro h
  apply (arithmeticSpecials_iff_point_envelope hb).mpr
  intro x
  have hx := hb.le_envelope (point x) (mem_singleton x)
  refine le_antisymm ((V.domain_isGreatest _).2 ⟨x, hx, rfl⟩) (le_of_not_gt fun hd => ?_)
  obtain ⟨σ, _, hg⟩ := V.exists_max_conjugate_near hb x hx (V.openPatch x x (V.covers x))
  exact (V.endOrder_rank_lt_of_drop hx (hb.mapsTo_envelope _ σ hx) hg hd).not_ge
    (h σ x (hd.trans_le (V.domain_mono (le_whole _))))

end Variation
end
end ZilberPink.Coordinates
