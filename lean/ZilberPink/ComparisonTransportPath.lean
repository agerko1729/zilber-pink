import ZilberPink.ComparisonAdjointPointwise
import ZilberPink.ASTransport

/-!
# Continuing a representation of Hodge tori along paths

The two pure weights need not coincide. At each nonzero
torus parameter, the matrix identity is real analytic
along plots of the smooth base.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter unitInterval
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r s d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x y z : X}

private theorem near_identity (L : M.LocalPlot univ x d) {f g : X → Mat s}
    (hf : AnalyticAt ℝ (f ∘ L.g) 0) (hg : AnalyticAt ℝ (g ∘ L.g) 0) :
    M.Near x (fun y => M.Near y (fun z => f z = g z) ↔ M.Near x (fun z => f z = g z)) := by
  by_cases he : M.Near x (fun z => f z = g z)
  · exact he.near.mono fun _ h => iff_of_true h he
  obtain ⟨ε,hε,ha⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hg.eventually_analyticAt)
  let B := Metric.ball (0 : Vec d) ε
  have h₁ : AnalyticOnNhd ℝ (f ∘ L.g) B := fun _ h => (ha h).1
  have h₂ : AnalyticOnNhd ℝ (g ∘ L.g) B := fun _ h => (ha h).2
  apply L.near_of_eventually
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) hε,L.plot.eventually_plot] with t ht hp
  refine iff_of_false ?_ he
  intro hy
  have h : ∀ᶠ v in 𝓝 (0 : Vec d), f (L.g (t+v)) = g (L.g (t+v)) :=
    hp.eventually_of_near (P := fun z => f z = g z) (by simpa only [add_zero] using hy)
  have hc : Tendsto (fun s : Vec d => s - t) (𝓝 t) (𝓝 0) := by
    simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec d => s-t)).tendsto t
  have hh : f ∘ L.g =ᶠ[𝓝 t] g ∘ L.g := by
    filter_upwards [hc.eventually h] with w hw
    simpa only [Function.comp_apply,add_sub_cancel] using hw
  have hu := h₁.eqOn_of_preconnected_of_eventuallyEq h₂ (convex_ball _ _).isPreconnected ht hh
  exact he (L.near_of_eventually (Eventually.mono (Metric.ball_mem_nhds _ hε) fun _ hz => hu hz))

private def markedOp (V : Variation M r) (b : ℂ) (e : RationalChange r) (i x : X) :=
  e.act (torusOperator V.weight V.label (V.H i x) b)

private theorem op_analytic (V : Variation M r) (b : ℂ) (e : RationalChange r) (L : M.LocalPlot univ x d) :
    AnalyticAt ℝ (markedOp V b e x ∘ L.g) 0 := by
  have ha : AnalyticAt ℝ (fun t => torusOperator V.weight V.label (V.H x (L.g t)) b) 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
      V.torusOperator_analyticAt L.plot (by rw [L.center];exact V.covers x) b i j
  let A := (MTQuotient.ofChange e).l.toContinuousLinearMap
  exact ((A.analyticAt _).restrictScalars (𝕜 := ℝ)).comp ha

variable {φ : Mat r → Mat s} {G : Set (Mat r)} {b : ℂ}

private def torusMatchGerm (V : Variation M r) (W : Variation M s) (φ : Mat r → Mat s) (b : ℂ)
    (e : RationalChange r) (f : RationalChange s) (i y : X) : Prop :=
  M.Near y (fun z => φ (markedOp V b e i z) = markedOp W b f i z)

private theorem near_match (L : M.LocalPlot univ x d) (hφ : RegularHom G φ) (hb : b ≠ 0)
    (e : RationalChange r) (f : RationalChange s) :
    M.Near x (fun y => torusMatchGerm V W φ b e f x y ↔ torusMatchGerm V W φ b e f x x) := by
  have he : (markedOp V b e x (L.g 0)).det ≠ 0 := by
    rw [markedOp,L.center,e.det_act]
    exact (V.markedGroup_rational (V.covers x)).det_ne
      (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ (V.polarized _ _ (V.covers x)).basis hb))
  have ha : AnalyticAt ℝ φ (markedOp V b e x (L.g 0)) := (hφ.analyticAt he).restrictScalars
  exact near_identity L (f:=φ ∘ markedOp V b e x) (ha.comp_of_eq (op_analytic V b e L) rfl) (op_analytic W b f L)

private theorem near_op (V : Variation M r) (hb : b ≠ 0) {i : X} (hi : y ∈ V.patch i)
    (e f : RationalChange r) (he : (V.transition hi (V.covers y)).comp f = e) :
    M.Near y (fun t => markedOp V b f⁻¹ y t = markedOp V b e⁻¹ i t) := by
  apply (V.near_chartRepresentation_transition hi (V.covers y)).mono
  intro t ht
  have hf : f⁻¹ = e⁻¹.comp (V.transition hi (V.covers y)) := by
    change V.transition hi (V.covers y) * f = e at he
    change f⁻¹ = e⁻¹ * _
    rw [← he,mul_inv_rev,inv_mul_cancel_right]
  rw [markedOp,markedOp,hf,RationalChange.comp_act]
  exact congrArg e⁻¹.act (ht.2.2.2 b hb)

variable [IrreducibleSpace X]

theorem transported_operator_eq (hs : M.Smooth) (hφ : RegularHom G φ) (hb : b ≠ 0)
    (h : M.Near z (fun y => φ (torusOperator V.weight V.label (V.H z y) b) =
      torusOperator W.weight W.label (W.H z y) b)) (γ : Path (M.point x) (M.point z)) :
    φ (torusOperator V.weight V.label (V.transportedFrame γ).val b) =
      torusOperator W.weight W.label (W.transportedFrame γ).val b := by
  let η := γ.symm
  let a := fun t : I => M.value (η t)
  let e := fun t : I => (V.transportAlong η t)⁻¹
  let f := fun t : I => (W.transportAlong η t)⁻¹
  let P := fun t : I => torusMatchGerm V W φ b (e t) (f t) (a t) (a t)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    obtain ⟨L⟩ := hs.2.exists_local_plot (a t)
    have hh : ∀ᶠ w in 𝓝 (η t), torusMatchGerm V W φ b (e t) (f t) (a t) (M.value w) ↔ P t :=
      (M.eventually_point_iff (a t) _).mpr (near_match L hφ hb (e t) (f t))
    filter_upwards [V.transportAlong_near η t,W.transportAlong_near η t,
      (η.continuous.tendsto t).eventually hh] with u hu hv he
    obtain ⟨hu,hu'⟩ := hu
    obtain ⟨hv,hv'⟩ := hv
    have hm := (near_op V hb hu _ _ hu').and (near_op W hb hv _ _ hv')
    apply propext
    rw [← he]
    constructor
    · intro h
      exact (hm.and h).mono fun _ ⟨⟨p,q⟩,r⟩ => (congrArg φ p.symm).trans (r.trans q)
    intro h
    exact (hm.and h).mono fun _ ⟨⟨p,q⟩,r⟩ => (congrArg φ p).trans (r.trans q.symm)
  have h₀ : P 0 := by
    have hr {l : ℕ} (g : RationalChange l) : g⁻¹.v = g.l := rfl
    simpa [hr,P,a,e,f,torusMatchGerm,markedOp,RationalChange.act,RationalChange.ofLattice,LinearMap.toMatrix'_id] using h
  have h₁ := (hl.apply_eq_of_preconnectedSpace 0 1).mp h₀
  simp only [P,a,e,f,η,transportAlong_one,Path.target,ProjectiveModel.value_point,transportChange_symm,inv_inv] at h₁
  rw [V.transported_torus_eq,W.transported_torus_eq]
  exact h₁.self

theorem LocalHodgeRepresentation.transported (h : V.LocalHodgeRepresentation W) (hs : M.Smooth) :
    ∃ (z : X) (φ : Mat r → Mat s), RegularHom (V.genericGroup z) φ ∧
      ∀ (x : X) (γ : Path (M.point x) (M.point z)) (b : ℂ), b ≠ 0 →
        φ (torusOperator V.weight V.label (V.transportedFrame γ).val b) =
          torusOperator W.weight W.label (W.transportedFrame γ).val b := by
  obtain ⟨z,_,hz⟩ := (V.group_isGreatest (whole X)).1
  obtain ⟨φ,hφ⟩ := h.preferred z
  have hr : RegularHom (V.genericGroup z) φ := by
    rw [V.genericGroup_eq_of_max hs hz]
    exact hφ.self.2.2.1
  exact ⟨z,φ,hr,fun _ γ b hb => transported_operator_eq hs hr hb (hφ.mono fun _ he => he.2.2.2 b hb) γ⟩

end
end ZilberPink.Coordinates.Variation
