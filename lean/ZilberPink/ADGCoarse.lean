import ZilberPink.ADGReal

/-!
# Stability through weight minus one
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {z t : α → ℂ}

structure Tests (l : Ultrafilter α) (X : α → Mat r) (z t : α → ℂ) : Prop where
  int : ∀ᶠ x in (l:Filter α), FixedSpan.Integral ((1:ℂ) • X x)
  real : ∀ᶠ x in (l:Filter α), bar (X x) = X x
  untwist : ModLimit l (fun x => E.twist F (X x) (z x) (t x)) (E.filt F 0) 0

def Stable (l : Ultrafilter α) (X : α → Mat r) (k : ℤ) : Prop :=
  ∀ᶠ y in (l:Filter α), ∀ᶠ x in (l:Filter α), X x-X y ∈ E.weight F k

theorem recover_sum {k : ℤ} (hk : k ≤ -2)
    (hw : ∀ᶠ x in (l:Filter α), X x ∈ E.weight F k)
    {A : Mat r} (hf : ModLimit l X (E.filt F 0 ⊔ E.weight F (k-1)) A)
    (hc : ∀ᶠ x in (l:Filter α), X x - bar (X x) ∈ E.filt F (-1) ⊔ E.weight F (k-1))
    (s : E.Idx F) (hs : k ≤ E.degree F s) :
    ∃ b : ℂ, Tendsto (fun x => E.entry F s (X x)) (l:Filter α) (𝓝 b) := by
  have hg : ModLimit l (bar ∘ X) (E.filt F (-1) ⊔ E.weight F (k-1)) A :=
    (hf.mono (sup_le_sup (E.anti F (by norm_num)) le_rfl)).congr hc
  obtain ⟨b,_,hb⟩ := E.recover F (by omega) s hs hw hf hg
  exact ⟨b,hb⟩

variable {E F} (h : E.Tests F l X z t)
include h

theorem Tests.coarse (hw : ∀ᶠ x in (l:Filter α), X x ∈ E.weight F 0)
    (hb : ∀ s : E.Idx F, E.degree F s = 0 → ∃ C : ℝ, ∀ᶠ x in (l:Filter α), ‖E.entry F s (X x)‖ ≤ C) :
    E.Stable F l X (-2) := by
  have hd : E.Stable F l X (-1) := by
    refine E.select_constant F _ fun s hs => ?_
    by_cases he : E.degree F s = 0
    · obtain ⟨C,hC⟩ := hb s he
      exact E.constant_entry F one_ne_zero h.int s hC
    exact ⟨0,hw.mono fun _ ha => (E.weight_iff F _ _).mp ha s (by omega)⟩
  obtain ⟨b,hb,hr⟩ := (hd.and h.real).exists
  let Y := fun i => X i - X b
  let U := E.filt F 0 ⊔ E.weight F (-2)
  have hh : ModLimit l X U 0 := (h.untwist.mono le_sup_left).congr <|
    hw.mono fun x hx => Submodule.mem_sup_right (E.twist_lower F hx (z x) (t x))
  have hf : ModLimit l Y U (0-X b) := hh.sub (ModLimit.of_tendsto tendsto_const_nhds)
  have hg : ModLimit l (bar ∘ Y) U (0-X b) := hf.congr <| h.real.mono fun x hx => by
    simp [Y,map_sub,hx,hr]
  refine E.select_constant F _ fun s hs => ?_
  obtain ⟨v,_,hv⟩ := E.recover F (k := -1) (p := 0) (q := 0) (by omega) s (by omega) hb hf hg
  have ht := hv.add_const (E.entry F s (X b))
  simp only [map_sub,sub_add_cancel] at ht
  exact ⟨_,E.constant_of_tendsto F one_ne_zero h.int s ht⟩

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
