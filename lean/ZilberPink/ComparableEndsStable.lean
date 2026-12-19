import ZilberPink.ComparableEndsAdvance

/-! # Simultaneous stabilization from Hodge tests modulo each lower weight -/

namespace ZilberPink.Coordinates.JointCusp.Grading

open Filter Matrix WeightEstimate WeightDescent
open scoped Topology

variable {α : Type} {l : Ultrafilter α} {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ}
    {M B : Mat r} {D : Chains M} {N : Fin k → Mat r}
    {x : α → Vec r} {z : α → Vec k} {b : Vec k} {K : ℝ}

theorem stabilizes (h : Grading D w a B N) (hw : w = 2*p)
    (hi : ∀ᶠ i in (l:Filter α), Integral (x i)) (ht : ∀ᶠ i in (l:Filter α), x i ∈ D.level 0)
    (hk : ∀ᶠ i in (l:Filter α), ‖D.keep (-1) (x i)‖ ≤ K)
    (hz : Tendsto (fun i => z i + star (z i)) (l:Filter α) (𝓝 b))
    (hf : D.Tests (l:Filter α) a B p (fun i => (action N (z i)).mulVec (x i))) :
    ∃ (v : Vec r) (s : Vec k) (c : α → Vec k), Integral v ∧ v ∈ D.level 0 ∧ Tendsto c (l:Filter α) (𝓝 s) ∧
      (action N s).mulVec v ∈ step a B p ∧
      ∀ᶠ i in (l:Filter α), x i = v ∧ (generator N (z i-c i)).mulVec v = 0 := by
  have he (n : ℕ) : Nonempty (Layer D N l x z (-(n:ℤ)-1)) := by
    induction n with
    | zero => exact h.first_layer hi ht hk
    | succ n ih =>
      obtain ⟨L⟩ := ih
      rw [show -(↑(n+1):ℤ)-1 = (-(n:ℤ)-1)-1 by omega]
      exact h.next hw hi hz hf (by omega) L ht
  obtain ⟨n,hn⟩ := D.exists_bottom
  obtain ⟨L⟩ := he n
  have hs := h.layer_limit (by omega) L hf
  rw [hn,sup_bot_eq] at hs
  have hv := L.stable
  simp only [hn,Submodule.mem_bot,sub_eq_zero] at hv
  obtain ⟨i,hi,he,_⟩ := (hi.and hv).exists
  exact ⟨L.u,L.b,L.c,he ▸ hi,L.top,L.limit,hs,hv⟩

end ZilberPink.Coordinates.JointCusp.Grading
