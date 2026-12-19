import ZilberPink.GramVolumeExpansion
import ZilberPink.GramVolumeOrbit
import ZilberPink.GramLeakMovement

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory Energy.Hermitian GramField GramLeak RiemannCover
open scoped ComplexOrder
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
    {G : Type} [Group G] (D : ArithmeticFrame.Deck M G)

/-- The expanding singular values alone need no additive dimensional error. -/
theorem translate_expansion {x y : M.Ω} {V W : Set M.Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) (g : G) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X Y : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → (∀ z ∈ W, H.value z = metric Y) →
          positive (relative ((ρ g)⁻¹.permMatrix ℂ) X Y) ≤ L*Real.sqrt (r*H.total (flat D).base) := by
  obtain ⟨L,hL,h⟩ := deck_variation D hV hW g
  refine ⟨L,hL,fun r ρ H hH X Y hx hy => ?_⟩
  have hT := H.pos ((flat D).deck g y)
  rw [H.equivariant,hy _ (mem_of_mem_nhds hW)] at hT
  change positive (relative ((rep ρ) g) X Y) ≤ _
  apply expansion X Y hT
  intro B hB
  linarith only [(abs_le.mp (h r ρ H hH X Y hx hy B hB)).1]

/-- The estimate holds for every deck permutation at once. -/
theorem displacement_bound [Finite G] {x : M.Ω} {V : Set M.Ω} (hV : V ∈ 𝓝 x) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (r : ℕ) (ρ : G →* Equiv.Perm (Fin r)) (H : FlatMetric (flat D) (rep ρ)),
      IntegrableOn H.baseDensity (flat D).base → ∀ X : Frame (Fin r),
        (∀ z ∈ V, H.value z = metric X) → ∀ g : G,
          displacement (ρ g) X ≤ L*Real.sqrt (r*H.total (flat D).base) := by
  classical
  letI := Fintype.ofFinite G
  choose L hL h using translate_expansion D hV hV
  let K := ∑ g, L g
  have hK : 0 ≤ K := Finset.sum_nonneg fun g _ => hL g
  refine ⟨K+K,add_nonneg hK hK,fun r ρ H hH X hx g => ?_⟩
  have hh (t : G) : positive (relative ((ρ t)⁻¹.permMatrix ℂ) X X) ≤
      K*Real.sqrt (r*H.total (flat D).base) := by
    refine (h t r ρ H hH X X hx hx).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact Finset.single_le_sum (fun a _ => hL a) (Finset.mem_univ t)
  have hp := hh g⁻¹
  rw [map_inv,inv_inv] at hp
  rw [displacement,add_mul]
  exact add_le_add (hh g) hp

theorem displacement_decay [Finite G] {x : M.Ω} {V : Set M.Ω} (hV : V ∈ 𝓝 x)
    {α : Type} (f : Filter α) (a : α → ℝ) (r : α → ℕ)
    (ρ : ∀ i, G →* Equiv.Perm (Fin (r i))) (H : ∀ i, FlatMetric (flat D) (rep (ρ i)))
    (X : ∀ i, Frame (Fin (r i))) (g : α → G)
    (hs : ∀ᶠ i in f, 0 ≤ a i ∧ 0 < r i ∧ IntegrableOn (H i).baseDensity (flat D).base ∧
      ∀ z ∈ V, (H i).value z = metric (X i))
    (he : Tendsto (fun i => a i^2 * ((H i).total (flat D).base/r i)) f (𝓝 0)) :
    Tendsto (fun i => a i * displacement (ρ i (g i)) (X i) / r i) f (𝓝 0) := by
  obtain ⟨L,hL,h⟩ := displacement_bound D hV
  have hlim : Tendsto (fun i => L*Real.sqrt (a i^2*((H i).total (flat D).base/r i))) f (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using he.sqrt.const_mul L
  refine squeeze_zero' (hs.mono fun i hi => div_nonneg (mul_nonneg hi.1 (displacement_le ..).1)
    (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [hs] with i hi
  have hr : (0:ℝ) < r i := Nat.cast_pos.mpr hi.2.1
  have hh := h _ (ρ i) (H i) hi.2.2.1 (X i) hi.2.2.2 (g i)
  apply (div_le_iff₀ hr).mpr
  refine (mul_le_mul_of_nonneg_left hh hi.1).trans_eq ?_
  have hscale (x : ℝ) : (r i:ℝ)*x = (r i:ℝ)^2*(x/r i) := by field_simp
  rw [hscale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hr.le,Real.sqrt_sq hi.1]
  ring

end
end ZilberPink.GramVolume
