import ZilberPink.GramFieldScalar
import ZilberPink.EnergyPathLift
import ZilberPink.YPPlane

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open GramField PathCover
variable {P : Finset ℂ} {w : punctured P}

theorem bounded_comp {U : Set ℂ} {Ω Ξ : Type} [TopologicalSpace Ω] [TopologicalSpace Ξ]
    {π : Ω → U} {q : Ξ → U} {v : Ξ → Ω} (hv : Continuous v) (hp : ∀ x, π (v x) = q x)
    {f : Ω → ℝ} {E : ℝ} (h : Bounded π f E) : Bounded q (f ∘ v) E := by
  intro A
  let T : Patch π := ⟨A.disk,v ∘ A.chart.lift,hv.comp A.chart.cont,
    fun z hz => (congrArg Subtype.val (hp _)).trans (A.chart.proj z hz)⟩
  exact h T

/-- Uniform scalar comparison along words, with the neighborhood
specified on the based path covering. -/
theorem word_variation {V : Set (Total w)} (hV : V ∈ 𝓝 (point w))
    (S : Finset (FundamentalGroup (punctured P) w)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : Total w → ℝ) (E : ℝ), 0 ≤ E → Bounded Total.proj f E →
      (∀ g z, z ∈ V → f (deck g z) = f (deck g (point w))) →
      ∀ v : List (FundamentalGroup (punctured P) w), (∀ a ∈ v, a ∈ S) →
        |f (deck v.prod (point w))-f (point w)| ≤ v.length*L*E := by
  classical
  let W := fun g : FundamentalGroup (punctured P) w => deck g⁻¹ ⁻¹' V
  have hW (g) : W g ∈ 𝓝 (deck g (point w)) := by
    apply (continuous_deck g⁻¹).continuousAt
    rwa [← deck_mul,mul_inv_cancel,deck_one]
  choose L hL h using fun g => oscillation (puncturedCover P w).cover (isOpen_punctured P) (hW g) hV
  let A := ∑ g ∈ S, L g
  refine ⟨A,Finset.sum_nonneg (fun i _ => hL i),fun f E hE hf hc v => ?_⟩
  have hj (g b : FundamentalGroup (punctured P) w) (hg : g ∈ S) :
      |f (deck (g*b) (point w))-f (deck b (point w))| ≤ A*E := by
    have hh : Bounded Total.proj (f ∘ deck b) E :=
      bounded_comp (continuous_deck b) (fun _ => rfl) hf
    have hu (z : Total w) (hz : z ∈ W g) : f (deck b z) = f (deck b (deck g (point w))) := by
      have ha := hc (g*b) (deck g⁻¹ z) hz
      rwa [deck_mul,deck_mul,← deck_mul g⁻¹ g,inv_mul_cancel,deck_one] at ha
    have ht := h g (f ∘ deck b) E hh hu (hc b)
    rw [deck_mul]
    exact ht.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hL a) hg) hE)
  induction v with
  | nil => simp [deck_one]
  | cons g v ih =>
    intro hg
    have hu := hj g v.prod (hg g (by simp))
    have hv := ih (fun i hi => hg i (List.mem_cons_of_mem _ hi))
    simp only [List.prod_cons,List.length_cons,Nat.cast_succ]
    refine (abs_sub_le _ (f (deck v.prod (point w))) _).trans ((add_le_add hu hv).trans_eq ?_)
    ring

end
end ZilberPink.GramVolume
