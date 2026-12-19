import ZilberPink.ADBWeight

/-!
# Matching the actual Hodge filtrations at two ends
-/

namespace ZilberPink.Coordinates

open WeightEstimate SplitLimit Matrix HodgeMinors Filter NormedSpace
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

namespace SplitLimit.GradedEnd

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {α : Type*}

structure Disk (E : GradedEnd w a) (Q : Matrix (Fin r) (Fin r) ℚ) (A H : ℂ → Mat r) : Prop where
  analytic : AnalyticAt ℂ A 0
  center : A 0 = E.L
  shift : Shift w a Q H (exp E.N)
  branches : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
    ∀ p, step a (phase E.N z * A t) p = step a (H z) p

def y (t : ℂ) : ℝ := (logCoord t).im

def R (F : GradedEnd w a) (e : RationalChange r) := e.v * F.N * e.l

def translated (E F : GradedEnd w a) (t s : ℂ) (T : Mat r) :=
  phase F.N (-logCoord s) * T * phase E.N (logCoord t)

structure Match (E F : GradedEnd w a) (l : Filter α) (t s : α → ℂ) (e : α → RationalChange r) : Prop where
  left : Tendsto t l (𝓝[≠] 0)
  right : Tendsto s l (𝓝[≠] 0)
  disks : ∃ Q A H B K, E.Disk Q A H ∧ F.Disk Q B K ∧ ∀ᶠ b in l, e b ∈ integralFlagTransports a Q Q
    (phase E.N (logCoord (t b)) * A (t b)) (phase F.N (logCoord (s b)) * B (s b))

variable {E F : GradedEnd w a} {l : Filter α} {t s : α → ℂ} {e : α → RationalChange r}
  {Q : Matrix (Fin r) (Fin r) ℚ} {A H : ℂ → Mat r}

theorem y_large (ht : Tendsto t l (𝓝[≠] 0)) : Tendsto (fun b => y (t b)) l atTop := logCoord_im.comp ht

theorem Disk.norms (h : E.Disk Q A H) (ht : Tendsto t l (𝓝[≠] 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in l, let z := logCoord (t b)
      Polarized w a Q (H z) ∧ (∀ p, step a (phase E.N z * A (t b)) p = step a (H z) p) ∧
      ∀ u, E.D.normSq z.im u ≤ C * DiskMetric.sq w a Q (H z) u ∧
        DiskMetric.sq w a Q (H z) u ≤ C * E.D.normSq z.im u := by
  obtain ⟨b,C,hC,hb⟩ := h.shift.norm_comparison E.nilp E.rel.n.1 E.D 1
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually h.branches,(y_large ht).eventually (eventually_gt_atTop (max 0 b)),
    ht.eventually self_mem_nhdsWithin] with x hx hy ht
  obtain ⟨hp,hz⟩ := max_lt_iff.mp hy
  exact ⟨(h.shift.horizontal _ hp).1,hx _ (exp_turn_logCoord ht),hb _ hz (logCoord_re _)⟩

theorem Match.integral (h : E.Match F l t s e) : ∀ᶠ b in l, (e b).integral := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h.disks
  exact he.mono fun _ hb => hb.1

theorem Match.bounds (h : E.Match F l t s e) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ b in l, ∀ u,
    F.D.normSq (y (s b)) ((e b).l.mulVec u) ≤ C * E.D.normSq (y (t b)) u ∧
    E.D.normSq (y (t b)) ((e b).v.mulVec u) ≤ C * F.D.normSq (y (s b)) u := by
  obtain ⟨Q,A,H,B,K,ha,hb,he⟩ := h.disks
  obtain ⟨C,hC,hc⟩ := ha.norms h.left
  obtain ⟨D,hD,hd⟩ := hb.norms h.right
  refine ⟨C*D,mul_pos hC hD,?_⟩
  filter_upwards [hc,hd,he] with b hc hd he u
  have hh : e b ∈ integralFlagTransports a Q Q (H (logCoord (t b))) (K (logCoord (s b))) :=
    ⟨he.1,he.2.1,fun p => by rw [← hc.2.1,← hd.2.1,he.2.2]⟩
  have hi (v) : DiskMetric.sq w a Q (K (logCoord (s b))) ((e b).l.mulVec v) =
      DiskMetric.sq w a Q (H (logCoord (t b))) v := quadratic_weilForm_transport hc.1 hd.1 hh v
  constructor
  · refine (hd.2.2 _).1.trans ?_
    rw [hi,mul_comm C D,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.2.2 u).2 hD.le
  refine (hc.2.2 _).1.trans ?_
  rw [← hi,mulVec_mulVec,(e b).lv,one_mulVec,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hd.2.2 u).2 hC.le

end SplitLimit.GradedEnd

theorem Variation.LogDisk.Lift.exists_gradedEnd {X : Type} [TopologicalSpace X] {n d : ℕ}
    {M : ProjectiveModel X n} {V : Variation M d} {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X}
    {T : RationalChange d} {D : V.LogDisk p r f x T} {H : ℂ → Mat d} (h : D.Lift H) :
    ∃ E : GradedEnd V.weight V.label, E.N = D.N ∧ E.Disk (V.Q x) D.A H := by
  obtain ⟨C⟩ := exists_chains D.rational D.nilp
  obtain ⟨B,hB,hF⟩ := h.exists_leading C
  exact ⟨⟨D.N,D.nilp,D.rational,C,D.A 0,D.det,_,B,hB,hF,h.lowers⟩,rfl,D.analytic,rfl,h.shift,h.branches⟩

end
end ZilberPink.Coordinates
