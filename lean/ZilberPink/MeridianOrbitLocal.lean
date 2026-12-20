import ZilberPink.ZEClass
import ZilberPink.ScottPlaces

/-! All ordinary meridians at the same end are conjugate in the based fundamental group. -/

namespace ZilberPink.MeridianOrbit

open Set Filter Function Arithmetic Trace Energy Energy.Characters
open scoped Topology
noncomputable section

variable {r : ℕ} {X Y Z : Plane}

open RiemannCover.Inertia PathCover Hermitian

theorem same_circle {F Ω : Type} [Group F] [TopologicalSpace Ω] {T : FlatCover F Ω}
    (hT : RightDeck T) {p : ℂ} {u : ℝ} {a b : F} (ha : PeripheralLoop T p u a) (hb : PeripheralLoop T p u b) :
    ∃ g : F, a = g * b * g⁻¹ := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy⟩ := hb
  obtain ⟨g,hg⟩ := T.transitive x y (Subtype.ext (hx.start.trans hy.start.symm))
  obtain ⟨γ,hγ⟩ := hx
  obtain ⟨δ,hδ⟩ := hy
  have he := T.cover.eq_of_comp_eq ( (T.continuous g).comp γ.continuous) δ.continuous
    (funext fun t => (T.preserves g (γ t)).trans (Subtype.ext ((hγ t).trans (hδ t).symm)))
    0 (by simpa only [comp_apply,γ.source,δ.source] using hg)
  have hh : T.deck (a*g) x = T.deck (g*b) x := by
    rw [hT.mul,hT.mul,hg,←γ.target,←δ.target]
    exact congrFun he 1
  exact ⟨g,eq_mul_inv_iff_mul_eq.mpr (hT.free _ hh)⟩

variable {P : Finset ℂ} {w : punctured P} {a b : FundamentalGroup (punctured P) w}

theorem same_place {p : Place} (ha : Meridian p a) (hb : Meridian p b) :
    ∃ g, a = g * b * g⁻¹ := by
  let hd := punctured_rightDeck P w
  cases p with
  | none =>
    obtain ⟨R,t,hR,ht,hU,ha⟩ := ha
    obtain ⟨S,u,hS,hu,hV,hb⟩ := hb
    obtain ⟨A,hA,rfl⟩ := (EndAngle.infinity_geometry hR).sheets_of_peripheral hd hU (hR.trans ht) (around_infinity hR ht) ha
    obtain ⟨B,hB,rfl⟩ := (EndAngle.infinity_geometry hS).sheets_of_peripheral hd hV (hS.trans hu) (around_infinity hS hu) hb
    obtain ⟨v,hv⟩ := exists_gt (max R S)
    have h₁ := lt_of_le_of_lt (le_max_left R S) hv
    have h₂ := lt_of_le_of_lt (le_max_right R S) hv
    exact same_circle hd (hA.peripheral (hR.trans h₁) (around_infinity hR h₁))
      (hB.peripheral (hS.trans h₂) (around_infinity hS h₂))
  | some p =>
    obtain ⟨R,t,ht,hR,hU,ha⟩ := ha
    obtain ⟨S,u,hu,hS,hV,hb⟩ := hb
    obtain ⟨A,hA,rfl⟩ := (EndAngle.finite_geometry p (ht.trans hR)).sheets_of_peripheral hd hU ht (around_finite ht hR) ha
    obtain ⟨B,hB,rfl⟩ := (EndAngle.finite_geometry p (hu.trans hS)).sheets_of_peripheral hd hV hu (around_finite hu hS) hb
    obtain ⟨v,hv,hv'⟩ := exists_between (lt_min (ht.trans hR) (hu.trans hS))
    exact same_circle hd (hA.peripheral hv (around_finite hv (hv'.trans_le (min_le_left _ _))))
      (hB.peripheral hv (around_finite hv (hv'.trans_le (min_le_right _ _))))

end
end ZilberPink.MeridianOrbit
