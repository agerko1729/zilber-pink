import ZilberPink.ADDRigidity
import ZilberPink.FlagMatch

/-!
# Uniform tests for markings under logarithmic comparison

An eventual test at each fixed intertwining marking, uniform
for bounded logarithmic differences, applies to every integral
flag identification. For a self-identification, the fixed
marking satisfies the flag equations throughout the germ.
-/

namespace ZilberPink.Coordinates

open Filter HodgeMinors
open scoped Topology

namespace LogPolynomial

variable {d : ℕ} {a : Fin d → ℤ} {F G : ℂ → ℂ → Mat d}

theorem Frame.flags_of_frequently {I : Type} {l : Filter I} {t L : I → ℂ} (hf : Frame F) (hg : Frame G)
    (h : Growth l t L)
    (hm : ∃ᶠ i in l, (F (t i) (L i)).det ≠ 0 ∧ (G (t i) (L i)).det ≠ 0 ∧
      ∀ p, step a (F (t i) (L i)) p = step a (G (t i) (L i)) p) :
    ∀ᶠ u in 𝓝 (0:ℂ), ∀ z, (F u z).det ≠ 0 → (G u z).det ≠ 0 → ∀ p, step a (F u z) p = step a (G u z) p := by
  have he (j k : Fin d) : ∀ᶠ u in 𝓝 (0:ℂ), ∀ z, flagMatch a (F u z) (G u z) (j,k) = 0 := by
    apply Form.eventually_zero _ h (hm.mono fun i hi =>
      congrFun ((flagMatch_eq_zero a hi.1 hi.2.1).mpr hi.2.2) (j,k))
    by_cases hj : a j < a k
    · simpa only [flagMatch,hj,↓reduceIte] using hf.adjugate.mul hg j k
    simpa only [flagMatch,hj,↓reduceIte] using (Form.of_analytic (analyticAt_const (v := (0:ℂ))))
  filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (he j))] with u hu z h₁ h₂
  exact (flagMatch_eq_zero a h₁ h₂).mp (funext fun jk => hu jk.1 jk.2 z)

end LogPolynomial

namespace LogPair

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {r s : ℝ} {f g : ℂ → X} {x : X} {P P' : RationalChange d}
    {D : V.LogDisk 0 r f x P} {E : V.LogDisk 0 s g x P'} {I : Type} {l : Filter I} {t v : I → ℂ}

def markings (D : V.LogDisk 0 r f x P) (E : V.LogDisk 0 s g x P') (t v : ℂ) :=
  integralFlagTransports V.label (V.Q x) (V.Q x) (D.frame t (logCoord t)) (E.frame v (logCoord v))

theorem Rigid.uniform (h : Rigid D E) (ht : Tendsto t l (𝓝[≠] 0)) (hv : Tendsto v l (𝓝[≠] 0))
    {B : I → RationalChange d → Prop}
    (hb : ∀ (e : RationalChange d) (c : ℚ) (C : ℝ), 0 < c → e.l * D.N = (c:ℂ) • (E.N * e.l) →
      ∀ᶠ i in l, e ∈ markings D E (t i) (v i) → ‖logCoord (v i) - (c:ℂ)*logCoord (t i)‖ ≤ C → B i e) :
    ∀ᶠ i in l, ∀ e ∈ markings D E (t i) (v i), B i e := by
  classical
  apply mem_iff_ultrafilter.mpr
  intro L hL
  by_contra hn
  have hbad : ∀ᶠ i in (L:Filter I), ∃ e ∈ markings D E (t i) (v i), ¬ B i e := by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with i hi
    push Not at hi
    exact hi
  let e := fun i => if h : ∃ e ∈ markings D E (t i) (v i), ¬ B i e then h.choose else 1
  have he : ∀ᶠ i in (L:Filter I), e i ∈ markings D E (t i) (v i) ∧ ¬ B i (e i) := by
    filter_upwards [hbad] with i hi
    simp only [e,dif_pos hi]
    exact hi.choose_spec
  obtain ⟨a,c,C,hc,ha,hh⟩ := h L t v e (ht.mono_left hL) (hv.mono_left hL) (he.mono fun _ h => h.1)
  obtain ⟨i,he,hh,hb⟩ := (he.and (hh.and ((hb a c C hc ha).filter_mono hL))).exists
  rw [hh.1] at he
  exact he.2 (hb he.1 hh.2)

theorem Rigid.markings_self (h : Rigid D D) (ht : Tendsto t l (𝓝[≠] 0)) (hv : Tendsto v l (𝓝[≠] 0)) :
    ∀ᶠ i in l, markings D D (t i) (t i) ⊆ markings D D (v i) (v i) := by
  apply h.uniform ht ht
  intro e _ _ _ _
  let F := fun t z => e.l * D.frame t z
  have hF : LogPolynomial.Frame F :=
    (LogPolynomial.Frame.analytic (A := fun _ => e.l) (fun _ _ => analyticAt_const)).mul D.polynomial_frame
  have hd : ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t (logCoord t)).det ≠ 0 ∧ (D.frame t (logCoord t)).det ≠ 0 := by
    filter_upwards [D.marked] with t ht
    have h₁ : (D.frame t (logCoord t)).det ≠ 0 := by
      rw [Variation.LogDisk.frame,Matrix.det_mul]
      exact mul_ne_zero (phase_det D.N _) ht.1
    exact ⟨by rw [show F t _ = _ from rfl,Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero h₁,h₁⟩
  by_cases hf : ∃ᶠ i in l, e ∈ markings D D (t i) (t i)
  · have hL := logCoord_growth (ht.mono_right nhdsWithin_le_nhds) (ht.eventually self_mem_nhdsWithin)
    have hm := hF.flags_of_frequently D.polynomial_frame hL ((hf.and_eventually (ht.eventually hd)).mono
      fun i h => ⟨h.2.1,h.2.2,fun p => (columnSpace_mul ..).trans (h.1.2.2 p)⟩)
    filter_upwards [hv.eventually hd,(hv.mono_right nhdsWithin_le_nhds).eventually hm] with i hd hm he _
    exact ⟨he.1,he.2.1,fun p => (columnSpace_mul ..).symm.trans (hm _ hd.1 hd.2 p)⟩
  exact (not_frequently.mp hf).mono fun _ hi he _ => (hi he).elim

end LogPair
end ZilberPink.Coordinates
