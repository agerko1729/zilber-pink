import ZilberPink.ClosedFamilyDisk

/-! Uniform metric comparisons extend along a connected domain. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable {α Y : Type} {l : Filter α} [TopologicalSpace Y] {H : α → Y → Mat r} {c : Y → ℂ} {x y z : Y}

def HasDisk (c : Y → ℂ) (l : Filter α) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : α → Y → Mat r) (x : Y) :=
  ∃ (U : Set ℂ) (b : ℂ → Y), IsOpen U ∧ c x ∈ U ∧ (∀ᶠ y in 𝓝 x, b (c y) = y) ∧
    ∀ᶠ i in l, ∀ z ∈ U, HorizontalAt w a Q (H i ∘ b) z

def Compare (l : Filter α) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : α → Y → Mat r) (x y : Y) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, Majorizes w a Q (H i x) (H i y) C

omit [TopologicalSpace Y] in
theorem Compare.trans (h : Compare l w a Q H x y) (h' : Compare l w a Q H y z) : Compare l w a Q H x z := by
  obtain ⟨C,hC,h⟩ := h
  obtain ⟨D,hD,h'⟩ := h'
  exact ⟨C*D,mul_nonneg hC hD,(h.and h').mono fun _ he => he.1.trans he.2 hC⟩

theorem HasDisk.polarized (h : HasDisk c l w a Q H x) : ∀ᶠ i in l, Polarized w a Q (H i x) := by
  obtain ⟨U,b,_,hx,he,hh⟩ := h
  filter_upwards [hh] with i hi
  simpa only [Function.comp_apply,he.self_of_nhds] using (hi _ hx).1

theorem HasDisk.compare (h : HasDisk c l w a Q H x) (hc : ContinuousAt c x) :
    ∀ᶠ y in 𝓝 x, Compare l w a Q H y x ∧ Compare l w a Q H x y := by
  obtain ⟨U,b,ho,hx,he,hh⟩ := h
  have ha := majorizes_local (w:=w) (a:=a) (Q:=Q) (ho.mem_nhds hx)
  filter_upwards [he,hc.eventually ha,hc.eventually (ho.eventually_mem hx)] with y hy hd hu
  have h₀ := he.self_of_nhds
  have hf : ∀ᶠ i in l, Majorizes w a Q (H i y) (H i x) (5/4) ∧ Majorizes w a Q (H i x) (H i y) (5/4) := by
    filter_upwards [hh] with i hi
    have hv := hd _ hi
    have ht : Majorizes w a Q ((H i ∘ b) (c x)) ((H i ∘ b) (c y)) (5/4) := comparison_symm (hi _ hx).1 (hi _ hu).1 hv
    simpa only [Function.comp_apply,hy,h₀] using And.intro hv ht
  exact ⟨⟨_,by norm_num,hf.mono fun _ h => h.1⟩,⟨_,by norm_num,hf.mono fun _ h => h.2⟩⟩

theorem compare_global [PreconnectedSpace Y] (hc : Continuous c) (h : ∀ x, HasDisk c l w a Q H x)
    (x y : Y) : Compare l w a Q H x y := by
  let f := fun z => Compare l w a Q H z y
  have hf : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).mpr fun z =>
    ((h z).compare hc.continuousAt).mono fun _ h => propext ⟨h.2.trans,h.1.trans⟩
  have he : Compare l w a Q H x y = Compare l w a Q H y y := hf.apply_eq_of_preconnectedSpace x y
  rw [he]
  exact ⟨1,zero_le_one,.of_forall fun _ _ _ => by simp⟩

end
end ZilberPink.Coordinates.ClosedFamily
