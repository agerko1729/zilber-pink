import ZilberPink.ACBPeripheral
import ZilberPink.MHIndex

/-!
# Monodromy on a horizontal half-plane lift

The splitting in a fixed reference fiber transforms
under horizontal translation by reverse transport
around the given peripheral loop.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PathCover Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X}

theorem exists_halfplane_marking (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    let T := V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)
    ∃ (k : ℝ) (A : ℂ → RationalChange d), 0 < k ∧
      ∀ z ∈ upper, M.HolomorphicCurveAt (f ∘ param p r k) z ∧ V.FlatAt x (f ∘ param p r k) A z ∧
        ∀ m : ℕ, A (z + ((m * stride k : ℝ) : ℂ)) = (T^m)⁻¹ * A z := by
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
  let T := V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)
  let A := fun z => V.transportChange γ * V.backChange (S z)
  have h₁ (z : ℂ) (hz : z ∈ upper) : A (z + (stride k : ℂ)) = T⁻¹ * A z := by
    have he : V.arcChange e (S (z + (stride k : ℂ))).path =
        V.arcChange e (S z).path * V.transportChange (ProjectiveModel.holomorphicTurn hf hr hr') := by
      apply RationalChange.eq_of_left_eq
      rw [RationalChange.mul_l,← hloop,hshift _ hz]
      exact V.arcChange_deck e b (S z)
    change V.transportChange γ * (V.arcChange e (S (z + (stride k : ℂ))).path)⁻¹ =
      T⁻¹ * (V.transportChange γ * (V.arcChange e (S z).path)⁻¹)
    rw [he]
    simp only [T,transportChange_trans_mul,transportChange_symm,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left]
  refine ⟨k,A,hk,fun z hz => ?_⟩
  have hflat : V.FlatAt (f (around p r 0)) (f ∘ param p r k) (fun t => V.backChange (S t)) z :=
    V.flatAt_of_lift (hc.continuousAt (isOpen_upper.mem_nhds hz))
      ((isOpen_upper.eventually_mem hz).mono fun t ht => ⟨he t ht,rfl⟩)
  refine ⟨(hf _ (hparam hz)).comp (EndCover.analytic ..),hflat.transport γ,fun m => ?_⟩
  change A _ = (T^m)⁻¹ * A z
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,Complex.ofReal_add,← add_assoc,h₁ _ (shift_upper hz _),ih,pow_succ,mul_inv_rev,mul_assoc]

end ZilberPink.Coordinates.Variation
