import ZilberPink.ADBWeight

/-!
# Convergence modulo a subspace of matrices
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

def ModLimit (l : Filter α) (X : α → Mat r) (U : Submodule ℂ (Mat r)) (A : Mat r) : Prop :=
  ∃ Z : α → Mat r, Tendsto Z l (𝓝 A) ∧ ∀ᶠ x in l, X x - Z x ∈ U

namespace ModLimit
variable {l : Filter α} {U W : Submodule ℂ (Mat r)} {A B : Mat r} {Y : α → Mat r}

theorem mono (h : ModLimit l X U A) (hh : U ≤ W) : ModLimit l X W A := by
  obtain ⟨Z,hz,hx⟩ := h
  exact ⟨Z,hz,hx.mono fun _ he => hh he⟩

theorem of_mem (h : ∀ᶠ x in l, X x ∈ U) : ModLimit l X U 0 :=
  ⟨fun _ => 0,tendsto_const_nhds,by simpa using h⟩

theorem of_tendsto (h : Tendsto X l (𝓝 A)) : ModLimit l X U A :=
  ⟨X,h,.of_forall fun _ => by simp⟩

theorem of_error (Y : α → Mat r) (h : ∀ᶠ x in l, Y x ∈ U) (he : Tendsto (fun x => X x-Y x) l (𝓝 0)) :
    ModLimit l X U 0 := ⟨_,he,by simpa only [sub_sub_cancel] using h⟩

theorem congr (h : ModLimit l X U A) (he : ∀ᶠ x in l, X x-Y x ∈ U) : ModLimit l Y U A := by
  obtain ⟨Z,hz,hx⟩ := h
  refine ⟨Z,hz,?_⟩
  filter_upwards [hx,he] with t ht he
  simpa only [sub_sub_sub_cancel_left] using U.sub_mem ht he

theorem sub (h : ModLimit l X U A) (h' : ModLimit l Y U B) :
    ModLimit l (fun x => X x - Y x) U (A-B) := by
  obtain ⟨Z,hz,hx⟩ := h
  obtain ⟨T,ht,hy⟩ := h'
  refine ⟨_,hz.sub ht,?_⟩
  filter_upwards [hx,hy] with x hx hy
  rw [sub_sub_sub_comm]
  exact U.sub_mem hx hy

theorem unique [l.NeBot] (h : ModLimit l X U A) (he : ModLimit l X U B) : A-B ∈ U := by
  obtain ⟨Z,hz,ht⟩ := h.sub he
  exact U.closed_of_finiteDimensional.mem_of_tendsto hz (ht.mono fun x hx => by
    simpa using U.neg_mem hx)

theorem test (h : ModLimit l X U A) (L : Mat r →ₗ[ℝ] Mat r) (he : ∀ v ∈ U, L v = 0) :
    Tendsto (fun x => L (X x)) l (𝓝 (L A)) := by
  obtain ⟨Z,hz,ht⟩ := h
  refine ((L.continuous_of_finiteDimensional.tendsto A).comp hz).congr' (ht.mono fun x hx => ?_)
  have hh := he _ hx
  rw [map_sub,sub_eq_zero] at hh
  exact hh.symm

end ModLimit

def bar : Mat r →ₗ[ℝ] Mat r where
  toFun A := A.map (starRingEnd ℂ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp [Complex.real_smul]

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
