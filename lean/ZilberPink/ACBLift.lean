import ZilberPink.ACBFlat
import ZilberPink.ACBPower
import ZilberPink.ZNDisk

/-!
# Flat marking after power substitution

Lift the exponential parameter to the path cover,
then use the finite-order peripheral action to
descend the lattice markings through a power.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PathCover Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) {p : ℂ} {r R : ℝ} {f : ℂ → X} {m : ℕ}

theorem exists_power_marking (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (hm : (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')).l ^ m = 1) :
    ∃ A : ℂ → RationalChange d, ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 →
      M.HolomorphicCurveAt (f ∘ powerDisk p r m) z ∧ V.FlatAt (f (around p r 0)) (f ∘ powerDisk p r m) A z := by
  let U := finiteEnd p R
  have hu := EndAngle.finite_geometry p (hr.trans hr')
  obtain ⟨k,hk,hparam⟩ := exists_positive_parameter p hr hr'
  have ht : ∀ t, around p r t ∈ U := around_finite hr hr'
  let G : C(U,M.Points) := ⟨fun t => M.point (f t.val),continuous_iff_continuousAt.mpr fun t =>
    (hf t.val t.property).continuousAt.comp continuous_subtype_val.continuousAt⟩
  let w := EndAngle.start ht
  let a : FundamentalGroup U w := .fromPath (Path.Homotopic.Quotient.mk (EndAngle.turn ht))
  let e := Homeomorph.refl M.Points
  let b := FundamentalGroup.map G w a
  have hloop : V.loopMatrices e (G w) b = (V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr')).l := by
    change (V.transportChange (((EndAngle.turn ht).map G.continuous).map e.continuous)).l = _
    rfl
  obtain ⟨L⟩ := exists_lift hk.ne' (X := plane hu.isOpen hu.connected w) hparam
    (EndAngle.peripheral_turn hu.isOpen hu.connected ht)
  let S : ℂ → Total (M.point (f (around p r 0))) := imagePath G (w := w) ∘ L.L
  have hc : ContinuousOn S upper := (continuous_imagePath G).comp_continuousOn L.cont
  have he (z : ℂ) (hz : z ∈ upper) : (S z).proj = M.point (f (param p r k z)) :=
    congrArg (M.point ∘ f) (L.coord z hz)
  have hshift (z : ℂ) (hz : z ∈ upper) : S (z + (stride k : ℂ)) = deck b (S z) := by
    dsimp only [S,Function.comp_apply]
    rw [L.shift _ hz]
    exact imagePath_deck G a (L.L z)
  let T := fun z => (V.arcChange e (S z).path).l
  have hpow (z : ℂ) (hz : z ∈ upper) (l : ℕ) :
      T (z + ((l * stride k : ℝ) : ℂ)) = T z * (V.loopMatrices e (G w) b)^l := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.cast_succ,add_mul,one_mul,Complex.ofReal_add,← add_assoc,pow_succ,← mul_assoc,← ih]
      unfold T
      rw [hshift _ (shift_upper hz _)]
      exact V.arcChange_deck e b (S _)
  let B := fun z => V.backChange (S z)
  have hper (z : ℂ) (hz : z ∈ upper) : B (z + ((m * stride k : ℝ) : ℂ)) = B z := by
    have he := hpow z hz m
    rw [hloop,hm,mul_one] at he
    exact congrArg Inv.inv (RationalChange.eq_of_left_eq he)
  let A := fun z => B (logParameter k m (Complex.log z))
  refine ⟨A,fun z hn hz => ?_⟩
  obtain ⟨g,hg,_,hh⟩ := logParameter_local (p := p) (r := r) hk hper hn hz
  have h₀ := hh.self_of_nhds
  have hp : powerDisk p r m z ∈ U := h₀.2.1 ▸ hparam h₀.1
  refine ⟨(hf _ hp).comp (analytic_powerDisk ..),V.flatAt_of_lift
    ((hc.continuousAt (isOpen_upper.mem_nhds h₀.1)).comp hg) ?_⟩
  filter_upwards [hh] with t ht
  exact ⟨(he _ ht.1).trans (congrArg (M.point ∘ f) ht.2.1),ht.2.2.symm⟩

end ZilberPink.Coordinates.Variation
