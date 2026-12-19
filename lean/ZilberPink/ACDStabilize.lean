import ZilberPink.ACDStep
import ZilberPink.ACDFlow

/-!
# Stabilization of integral vectors

Only the initial quotient is assumed bounded. The successive
negative quotients stabilize thanks to the linear recovery
map and discreteness of the projected integral lattice.
-/

namespace ZilberPink.Coordinates.WeightDescent

open Set Filter
open scoped Topology

variable {I : Type}

theorem Integral.real {u : Space I} (h : Integral u) : star u = u := by
  funext i
  obtain ⟨n,hn⟩ := h i
  simp [← hn]

namespace Model

variable [Fintype I] {α : Type} (D : Model I) {l : Ultrafilter α}
    {u : α → Space I} {z : α → ℂ} {m j : ℕ}

private theorem constant_mod (hj : j ≤ D.d)
    (hu : ∀ᶠ x in (l : Filter α), u x ∈ D.W ∧ Integral (u x))
    (hN : ∀ᶠ x in (l : Filter α), D.J j (D.N (u x)) = 0)
    (hbd : ∃ C : ℝ, ∀ᶠ x in (l : Filter α), ‖D.J j (u x)‖ ≤ C)
    (hp : Tendsto (fun x => D.P j (D.flow m (z x) (u x))) (l : Filter α) (𝓝 0)) :
    ∃ a ∈ D.W, Integral a ∧ D.J j (D.N a) = 0 ∧ D.P j a = 0 ∧
      ∀ᶠ x in (l : Filter α), D.J j (u x) = D.J j a := by
  obtain ⟨C,hC⟩ := hbd
  let S := {v : Space I | Integral v ∧ ‖v‖ ≤ C}
  have hs : S.Finite := MetricCompact.finite_integral_norm_le C
  letI := hs.to_subtype
  have h : ∀ᶠ x in (l : Filter α), ∃ v : S, D.J j (u x) = v.val := by
    filter_upwards [hu,hC] with x hx hh
    exact ⟨⟨_,D.integral j hj _ hx.2,hh⟩,rfl⟩
  obtain ⟨v,hv⟩ := Ultrafilter.eventually_exists_iff.mp h
  obtain ⟨x,⟨hx,hi⟩,hn,he⟩ := (hu.and (hN.and hv)).exists
  have hh := hv.mono fun _ h => h.trans he.symm
  refine ⟨u x,hx,hi,hn,?_,hh⟩
  have ht : Tendsto (fun _ : α => D.P j (u x)) (l : Filter α) (𝓝 0) := by
    refine hp.congr' ?_
    filter_upwards [hN,hh] with y hy hh
    exact (D.zero_order hj hy _ _).trans (D.test_eq hj hh)
  exact tendsto_nhds_unique tendsto_const_nhds ht

theorem stabilizes (hz : Tendsto (fun x => (z x).im) (l : Filter α) atTop)
    (hu : ∀ᶠ x in (l : Filter α), u x ∈ D.W ∧ Integral (u x))
    (hbd : ∃ C : ℝ, ∀ᶠ x in (l : Filter α), ‖D.J 0 (u x)‖ ≤ C)
    (hp : ∀ j ≤ D.d, Tendsto (fun x => D.P j (D.flow m (z x) (u x))) (l : Filter α) (𝓝 0)) :
    ∃ a ∈ D.W, Integral a ∧ D.N a = 0 ∧ D.P D.d a = 0 ∧ ∀ᶠ x in (l : Filter α), u x = a := by
  have h (j : ℕ) (hj : j ≤ D.d) :
      ∃ a ∈ D.W, Integral a ∧ D.J j (D.N a) = 0 ∧ D.P j a = 0 ∧
        ∀ᶠ x in (l : Filter α), D.J j (u x) = D.J j a := by
    induction j with
    | zero => exact D.constant_mod hj hu (hu.mono fun _ h => D.first _ h.1) hbd (hp 0 hj)
    | succ j ih =>
      have hj' : j < D.d := hj
      obtain ⟨a,ha,hi,hN,hP,he⟩ := ih hj'.le
      have ht : Tendsto (fun x => D.P (j+1) (u x + z x • D.N a)) (l : Filter α) (𝓝 0) :=
        (hp (j+1) hj).congr' (he.mono fun x h => D.next_order hj' h hN m (z x))
      obtain ⟨hn,b,hb⟩ := D.step hj' ha hi.real hP hN hz ((hu.mono fun _ h => h.2.real).and he) ht
      have h₁ : ∀ᶠ x in (l : Filter α), D.J (j+1) (D.N (u x)) = 0 :=
        he.mono fun _ h => (D.lower_eq hj' h).trans hn
      have h₂ : ∀ᶠ x in (l : Filter α), ‖D.J (j+1) (u x)‖ ≤ ‖b‖+1 :=
        (hb.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))).mono fun _ h => h.le
      exact D.constant_mod hj hu h₁ ⟨_,h₂⟩ (hp (j+1) hj)
  obtain ⟨a,ha,hi,hn,hp,he⟩ := h D.d le_rfl
  exact ⟨a,ha,hi,D.last (hn.trans (map_zero _).symm),hp,he.mono fun _ hx => D.last hx⟩

end Model
end ZilberPink.Coordinates.WeightDescent
