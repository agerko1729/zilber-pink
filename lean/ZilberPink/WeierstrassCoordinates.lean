import ZilberPink.AnalyticDirections
import ZilberPink.WeierstrassPreparation

/-!
# Linear coordinates for Weierstrass preparation

A single choice of linear coordinates works at every center on
a connected open set where the function is nontrivial. The
polynomial degree and coefficients depend on the center.
-/

namespace ZilberPink.Coordinates.Weierstrass

open Filter Module Set
open scoped Topology

variable {d : ℕ} {U : Set (Vec (d + 1))} {f : Vec (d + 1) → ℂ}

/-- Any nonzero vector can be the last coordinate direction. -/
theorem coordinates_of_direction {v : Vec (d + 1)} (hv : v ≠ 0) :
    ∃ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), ∀ z : ℂ, e (0, z) = z • v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let L : Vec (d + 1) →ₗ[ℂ] ℂ := LinearMap.proj i
  have hL : L ≠ 0 := fun h => hi (DFunLike.congr_fun h v)
  have hd : finrank ℂ L.ker = d := by
    have h : finrank ℂ L.ker + 1 = d + 1 := by
      simpa only [Vec, finrank_pi, Fintype.card_fin] using Dual.finrank_ker_add_one_of_ne_zero hL
    exact Nat.add_right_cancel h
  let J := (finBasisOfFinrankEq ℂ L.ker hd).equivFun.symm
  let D := (L.ker.subtype.comp J.toLinearMap).comp (LinearMap.fst ℂ (Vec d) ℂ) +
    (LinearMap.snd ℂ (Vec d) ℂ).smulRight v
  have hinj : Function.Injective D := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t, z⟩ h
    change (J t).val + z • v = 0 at h
    have h₀ : (J t).val i = 0 := (J t).property
    have hz : z * v i = 0 := by simpa [h₀] using congrFun h i
    have hz' := (mul_eq_zero.mp hz).resolve_right hi
    rw [hz', zero_smul, add_zero] at h
    exact Prod.ext (J.map_eq_zero_iff.mp (Subtype.ext h)) hz'
  have heq : finrank ℂ (Vec d × ℂ) = finrank ℂ (Vec (d + 1)) := by
    simp only [finrank_prod, finrank_self, Vec, finrank_pi, Fintype.card_fin]
  let e := (LinearEquiv.ofBijective D
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hinj⟩).toContinuousLinearEquiv
  refine ⟨e, fun z => ?_⟩
  change (J 0).val + z • v = z • v
  simp

theorem exists_finite_order_coordinates (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hn : ∃ x ∈ U, f x ≠ 0) :
    ∃ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1),
      ∀ x ∈ U, analyticOrderAt (fun z : ℂ => f (x + e (0, z))) 0 < ⊤ := by
  have hw : ({0}ᶜ : Set (Vec (d + 1))).Nonempty := ⟨1, one_ne_zero⟩
  obtain ⟨v, hv, h⟩ := exists_finite_order_direction ho hc hf hn isClosed_singleton.isOpen_compl hw
  obtain ⟨e, he⟩ := coordinates_of_direction hv
  exact ⟨e, fun x hx => by simpa only [he] using h x hx⟩

/-- The same linear change of coordinates allows local preparation
at every point of a connected open domain. -/
theorem exists_preparation_coordinates (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (hn : ∃ x ∈ U, f x ≠ 0) :
    ∃ e : (Vec d × ℂ) ≃L[ℂ] Vec (d + 1), ∀ x ∈ U,
      ∃ (m : ℕ) (c : Vec d → Vec m) (g : Vec d × ℂ → ℂ),
        analyticOrderAt (fun z : ℂ => f (x + e (0, z))) 0 = (m : ℕ∞) ∧
        AnalyticAt ℂ c 0 ∧ c 0 = 0 ∧ AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
        ∀ᶠ p in 𝓝 0, f (x + e p) = monic (c p.1) p.2 * g p := by
  obtain ⟨e, he⟩ := exists_finite_order_coordinates ho hc hf hn
  refine ⟨e, fun x hx => ?_⟩
  have he' : AnalyticAt ℂ (fun p => x + e p) 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
  have ha : AnalyticAt ℂ (fun p => f (x + e p)) 0 := (hf x hx).comp_of_eq he' (by simp)
  have hm := (Nat.cast_analyticOrderNatAt (he x hx).ne).symm
  obtain ⟨c, g, h⟩ := preparation ha hm
  exact ⟨_, c, g, hm, h⟩

end ZilberPink.Coordinates.Weierstrass
