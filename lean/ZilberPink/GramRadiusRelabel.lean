import ZilberPink.GramRadiusInvariant
import ZilberPink.GramLeakMovement

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak GramVolume MeasureTheory RiemannCover PathCover CauchyGate FrameTaylor
variable {P : Finset ℂ}

section
variable {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G] {D : ArithmeticFrame.Deck M G}
    {h : M.IsArithmetic} (F : ArithmeticFrame.Frame D h) {r : ℕ} (ρ : G →* Equiv.Perm (Fin r))
    (X : Frame (Fin r)) (d l : ℕ) (a : ℝ)

def charge : Step M (Fin r) → ℝ
  | .path u v _ => logVol (F.cauchyTransport ρ u v d l)+d*a
  | .perm p => d*(positive (relative (p⁻¹.permMatrix ℂ) X X)+r*Real.log 2/2)

private theorem expense_bound {Z : Frame (Fin r)} (hZ : Parallel ρ Z) (ha : leak 1 Z X + leak 1 X Z ≤ a)
    (s : List (Step M (Fin r))) :
    expense (Step.actual F ρ d l) (fun _ => copies d X) s ≤ (s.map (charge F ρ X d l a)).sum := by
  have hstep (i : Step M (Fin r)) : leak (Step.actual F ρ d l i) (copies d X) (copies d X) ≤ charge F ρ X d l a i := by
    cases i with
    | path u v γ =>
      have h := change_frame (F.cauchyTransport ρ u v d l) (copies d X) (copies d Z) (copies d X) (copies d Z)
      rw [identity_repeat,identity_repeat,leak_of_intertwine (commute_transport F ρ u v d l Z hZ).eq] at h
      rw [Step.actual,charge]
      linarith only [h,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) d)]
    | perm p =>
      rw [Step.actual,charge,leak_register]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      simpa only [leak,Fintype.card_fin] using logVol_le_positive (relative (p⁻¹.permMatrix ℂ) X X)
  induction s with
  | nil => simp [expense]
  | cons i s ih => simpa only [expense,List.map_cons,List.sum_cons] using add_le_add (hstep i) ih

end

/-- Relabelings outside the deck image incur their own one-way
spectral cost at the marked ellipsoid. -/
theorem mixed_gate {w : punctured P} {A : Disk} (ha : A.region ⊆ punctured P) (hw : A.center = w.val) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (F : ArithmeticFrame.Frame D h)
        (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ (x : M.layer w) (X : Frame (Fin r)),
        H.value x.val = metric X → ∀ (j : ℕ) (c : ℝ), 0 ≤ c → Control H A j c →
        ∀ (s t : List (Step M (Fin r))) (d l : ℕ),
          let U := gate (product F ρ d l s) (product F ρ d l t)
          let Z := double (copies d X)
          let a := charge F ρ X d l (cost M.S.degree j r L (H.total (flat D).base) c)
          leak U⁻¹ Z Z = leak U Z Z ∧ leak U Z Z ≤ 11*slack (Modes (Fin r) d)+2*(s.map a).sum+(t.map a).sum := by
  obtain ⟨L,hL,h⟩ := exists_invariant ha hw
  refine ⟨L,hL,fun n M _ G _ _ D k F r ρ H hi x X hx j c hc hδ s t d l => ?_⟩
  obtain ⟨Z,hZ,hb⟩ := h n M G D r ρ H hi x X hx j c hc hδ
  have hs := expense_bound F ρ X d l _ hZ hb s
  have ht := expense_bound F ρ X d l _ hZ hb t
  have hq := cauchy_loops F ρ d l s t (fun _ => copies d X) (fun _ => copies d X) rfl rfl rfl
  exact ⟨hq.1,hq.2.trans (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num)) _) ht)⟩

end
end ZilberPink.GramRadius
