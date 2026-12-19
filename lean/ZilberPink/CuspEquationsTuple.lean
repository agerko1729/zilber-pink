import ZilberPink.CuspEquationsRecover
import ZilberPink.CuspEquationsMonomials
import ZilberPink.CuspEquationsCompact

/-! # Local equations for simultaneous classes with bounded offsets -/

namespace ZilberPink.Coordinates.JointCusp

open WeightEstimate WeightDescent Matrix Filter Set ComplexGerms
open scoped Topology Matrix.Norms.Elementwise

variable {k d r : ℕ} {I : Type} [Fintype I] {N : Fin k → Mat r} {v : I → Vec r} {w p : ℤ} {a : Fin r → ℤ}
    {F H : Vec k × Vec d → Mat r} {M : Mat r} {D : Chains M}

theorem Logs.mem_step (hn : Logs N) (v : Vec r) (z : Vec k) (B : Mat r) :
    v ∈ step a (action N z * B) p ↔ (action N (-z)).mulVec v ∈ step a B p := by
  rw [step,columnSpace_mul]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rw [mulVec_mulVec,← action_add hn.commute,neg_add_cancel,action_zero,one_mulVec]
    exact hu
  intro hv
  exact ⟨_,hv,by rw [mulVec_mulVec,← action_add hn.commute,add_neg_cancel,action_zero,one_mulVec]⟩

theorem Grading.tuple_test (h : Grading D w a (F 0) N) (hw : w = 2*p) (hF : Unwinds a H N F)
    (hi : ∀ i, Integral (v i)) (ht : ∀ i, v i ∈ D.level 0) (C : ℝ)
    (L : (Vec k × Vec d) → Vec k → Prop) (hL : ∀ b, ZerosAt {y : (Vec k × Vec d) × Vec k | L y.1 y.2} (0,b))
    (hl : ∀ x z u, (∀ i, (action N (-z)).mulVec (v i) = (action N (-u)).mulVec (v i)) → (L x z ↔ L x u)) :
    ∃ A : Set (Vec k × Vec d), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, ∀ z, down z = x.1 →
      ((∀ i, v i ∈ step a (H (z,x.2)) p) → (∀ i, ∃ c, ‖c‖ ≤ C ∧ direction N (v i) (z-c) = 0) → L x z → x ∈ A) ∧
      (x ∈ A → ∃ u, down u = x.1 ∧ L x u ∧ ∀ i, v i ∈ step a (H (u,x.2)) p) := by
  obtain ⟨P⟩ := h.logs.exists_offsetProjection hi
  obtain ⟨K,hK⟩ := P.bounded C
  let g := P.system a p F
  let q := fun t : (Vec k × Vec d) × Vec k => P.equation t.1.1 t.2
  have hq (b : Vec k) : AnalyticAt ℂ q (0,b) :=
    analyticAt_pi_iff.mpr fun i => P.analytic_equation (analyticAt_fst.comp analyticAt_fst) analyticAt_snd i
  obtain ⟨A,hA,ha⟩ := zeros_compact_projection (g := g) (P.analytic_system h.logs hF.analytic hF.det)
    (fun b => (ZerosAt.finiteDimensional (hq b)).inter (hL b)) (fun _ hb => P.recover h hw hF.analytic (fun i => (hi i).real) ht hb) (isCompact_closedBall 0 K)
  refine ⟨A,hA,?_⟩
  have hd : ∀ᶠ x in 𝓝 0, (F x).det ≠ 0 :=
    hF.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hF.det)
  filter_upwards [ha,hF.branches,hd] with x hx h₁ hd z hz
  have hf (u : Vec k) (hu : down u = x.1) :
      g (x,P.J u) = 0 ↔ ∀ i, v i ∈ step a (H (u,x.2)) p := by
    have hh (i : I) : residual a p N F (v i) (x,P.J u) = 0 ↔ v i ∈ step a (H (u,x.2)) p := by
      rw [residual_zero hd,← map_neg,P.action_eq h.logs,← h₁ _ hu,h.logs.mem_step]
    constructor
    · exact fun he i => (hh i).mp (congrFun (congrArg Prod.snd he) i)
    intro he
    exact Prod.ext (sub_eq_zero.mpr (P.idempotent u).symm) (funext fun i => (hh i).mpr (he i))
  have hs (t : Vec k) : L x (P.J t) ↔ L x t := hl x _ _ (by
    intro i
    rw [← map_neg,P.action_eq h.logs])
  constructor
  · intro he hc hv
    refine hx.1 (P.J z) (mem_closedBall_zero_iff.mpr (hK z hc)) ((hf z hz).mpr he) ⟨?_,(hs z).mpr hv⟩
    change P.equation x.1 (P.J z) = 0
    rw [← hz]
    exact funext ((P.equation_iff z _).mpr rfl)
  intro he
  obtain ⟨c,hc,he,hv⟩ := hx.2 he
  have hc' : P.J c = c := (sub_eq_zero.mp (congrArg Prod.fst hc)).symm
  have he' : ∀ i, P.equation (down z) c i = 0 := by rw [hz]; exact fun i => congrFun he i
  obtain ⟨u,hu,hj⟩ := P.branch z c hc' he'
  change L x c at hv
  exact ⟨u,hu.trans hz,(hs u).mp (hj.symm ▸ hv),(hf u (hu.trans hz)).mp (hj.symm ▸ hc)⟩

theorem Grading.tuple_equations (h : Grading D w a (F 0) N) (hw : w = 2*p) (hF : Unwinds a H N F)
    (hi : ∀ i, Integral (v i)) (ht : ∀ i, v i ∈ D.level 0) (C : ℝ) :
    ∃ A : Set (Vec k × Vec d), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, ∀ z, down z = x.1 →
      ((∀ i, v i ∈ step a (H (z,x.2)) p) → (∀ i, ∃ c, ‖c‖ ≤ C ∧ direction N (v i) (z-c) = 0) → x ∈ A) ∧
      (x ∈ A → ∃ u, down u = x.1 ∧ ∀ i, v i ∈ step a (H (u,x.2)) p) := by
  obtain ⟨A,hA,he⟩ := h.tuple_test hw hF hi ht C (fun _ _ => True) (fun _ => ⟨∅,by simp,by simp⟩)
    (fun _ _ _ _ => Iff.rfl)
  exact ⟨A,hA,by simpa only [true_implies,true_and] using he⟩

end ZilberPink.Coordinates.JointCusp
