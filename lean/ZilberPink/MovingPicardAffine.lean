import ZilberPink.MovingPicardRadial

/-!
# Analytic continuation of an affine linear system
-/

/-!
## All directional equations persist on the full ball
-/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

open Coordinates

variable {d m : ℕ} {R B : ℝ} {c : Vec d}
    {A : Fin m → Fin m → Vec d × Vec d → ℂ} {f : Vec d → Vec m}

theorem exists_extension (hr : 0 < R) (hb : 0 ≤ B) (hl : (m:ℝ)*B < 1)
    (ha : ∀ i j x, x ∈ ball c R → ∀ v, AnalyticAt ℂ (A i j) (x,v))
    (hs : ∀ i j x, x ∈ ball c R → ∀ v, ‖v‖ < R → ‖A i j (x,v)‖ ≤ B)
    (hf : ∀ᶠ y in 𝓝 c, SolvesAt A f y) :
    ∃ g : Vec d → Vec m, g =ᶠ[𝓝 c] f ∧ ∀ t ∈ ball c R, SolvesAt A g t := by
  obtain ⟨g,he,hg⟩ := exists_radial_extension hr hb hl ha hs hf
  refine ⟨g,he,fun t ht => ⟨hg t ht,fun v i => ?_⟩⟩
  let L := fun x => fderiv ℂ g x v i
  let H := fun x => ∑ j, A i j (x,v) * g x j
  have hL : AnalyticOnNhd ℂ L (ball c R) := fun x hx => analyticAt_pi_iff.mp
    (((ContinuousLinearMap.apply ℂ (Vec m) v).analyticAt _).comp (hg x hx).fderiv) i
  have hH : AnalyticOnNhd ℂ H (ball c R) := by
    intro x hx
    apply Finset.analyticAt_fun_sum
    intro j _
    have ha' : AnalyticAt ℂ (fun x => A i j (x,v)) x :=
      (ha i j x hx v).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    exact ha'.mul (analyticAt_pi_iff.mp (hg x hx) j)
  have hh : L =ᶠ[𝓝 c] H := by
    filter_upwards [he.eventuallyEq_nhds,hf] with x he hf
    unfold L H
    rw [he.fderiv_eq,he.self_of_nhds]
    exact hf.2 _ _
  exact hL.eqOn_of_preconnected_of_eventuallyEq hH (convex_ball _ _).isPreconnected (mem_ball_self hr) hh ht

end
end ZilberPink.MovingPicard

/-! ## Continuation of the affine system -/

namespace ZilberPink.MovingPicard

open Set Filter Metric
open scoped Topology unitInterval
noncomputable section

open Coordinates

variable {d m : ℕ} {R B : ℝ} {c : Vec d}
    {A : Fin m → Fin (m+1) → Vec d × Vec d → ℂ} {f : Vec d → Vec m}

def AffineAt (A : Fin m → Fin (m+1) → Vec d × Vec d → ℂ) (f : Vec d → Vec m) (x : Vec d) : Prop :=
  AnalyticAt ℂ f x ∧ ∀ v i, fderiv ℂ f x v i = ∑ j, A i j (x,v) * (Fin.cons 1 (f x) : Vec (m+1)) j

private theorem entry_diff {f : Vec d → Vec m} {x : Vec d} (h : AnalyticAt ℂ f x) (v : Vec d) (i : Fin m) :
    fderiv ℂ f x v i = fderiv ℂ (fun t => f t i) x v :=
  (DFunLike.congr_fun (fderiv_apply h.differentiableAt i) v).symm

theorem exists_affine_extension (hr : 0 < R) (hb : 0 ≤ B) (hl : ((m:ℝ)+1)*B < 1)
    (ha : ∀ i j x, x ∈ ball c R → ∀ v, AnalyticAt ℂ (A i j) (x,v))
    (hs : ∀ i j x, x ∈ ball c R → ∀ v, ‖v‖ < R → ‖A i j (x,v)‖ ≤ B)
    (hf : ∀ᶠ y in 𝓝 c, AffineAt A f y) :
    ∃ g : Vec d → Vec m, g =ᶠ[𝓝 c] f ∧ ∀ t ∈ ball c R, AffineAt A g t := by
  let C : Fin (m+1) → Fin (m+1) → Vec d × Vec d → ℂ := Fin.cons (fun _ _ => 0) A
  let p : Vec d → Vec (m+1) := fun t => Fin.cons 1 (f t)
  have hh (i j : Fin (m+1)) (x : Vec d) (hx : x ∈ ball c R) (v : Vec d) :
      AnalyticAt ℂ (C i j) (x,v) := by
    refine Fin.cases ?_ (fun k => ?_) i
    · exact analyticAt_const
    exact ha _ _ _ hx v
  have hk (i j : Fin (m+1)) (x : Vec d) (hx : x ∈ ball c R) (v : Vec d) (hv : ‖v‖ < R) :
      ‖C i j (x,v)‖ ≤ B := by
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [C,Fin.cons_zero,norm_zero] using hb
    exact hs _ _ _ hx v hv
  have hp : ∀ᶠ y in 𝓝 c, SolvesAt C p y := by
    filter_upwards [hf] with y h
    have ha : AnalyticAt ℂ p y := by
      apply analyticAt_pi_iff.mpr
      intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · exact analyticAt_const
      exact analyticAt_pi_iff.mp h.1 k
    refine ⟨ha,fun v i => ?_⟩
    rw [entry_diff ha]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [p,C]
    simpa only [p,C,Fin.cons_succ,← entry_diff h.1] using h.2 v k
  obtain ⟨G,he,hg⟩ := exists_extension hr hb (by simpa using hl) hh hk hp
  have hg₀ : EqOn (fun x => G x 0) (fun _ => (1:ℂ)) (ball c R) := by
    have ha : AnalyticOnNhd ℂ (fun x => G x 0) (ball c R) := fun t ht => analyticAt_pi_iff.mp (hg t ht).1 0
    apply ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected (mem_ball_self hr)
    exact he.mono fun t h => congrFun h 0
  let g := fun t => Fin.tail (G t)
  refine ⟨g,he.mono fun t h => congrArg Fin.tail h,fun t ht => ?_⟩
  have ha : AnalyticAt ℂ g t := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (hg t ht).1 i.succ
  have hc : G t = Fin.cons 1 (g t) := by
    change G t = Fin.cons 1 (Fin.tail (G t))
    rw [← show G t 0 = 1 from hg₀ ht,Fin.cons_self_tail]
  refine ⟨ha,fun v i => ?_⟩
  rw [entry_diff ha]
  change fderiv ℂ (fun y => G y i.succ) t v = _
  rw [← entry_diff (hg t ht).1,(hg t ht).2,hc]
  rfl

end
end ZilberPink.MovingPicard
