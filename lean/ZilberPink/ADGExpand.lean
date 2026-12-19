import ZilberPink.ADGCoarse

/-!
# First-order terms in the two-disk comparison
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Set Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ}
    (E F : GradedEnd w a)

open Filter
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Ultrafilter α} {X : α → Mat r}

variable {z t : α → ℂ} {T : Mat r} {k : ℤ}

theorem expand {Y D P : Mat r} (hy : Y-T ∈ E.weight F k) (u v : ℂ)
    (hd : E.twist F T u v - P - D ∈ E.weight F (k-1)) :
    E.twist F Y u v - P - (Y-T+D) ∈ E.weight F (k-1) := by
  have he := E.mono F (show k-2 ≤ k-1 by omega) (E.twist_lower F hy u v)
  rw [show E.twist F Y u v - P - (Y-T+D) =
    (E.twist F (Y-T) u v - (Y-T)) + (E.twist F T u v - P - D) by
      simp only [twist,sub_mul,mul_sub]
      abel]
  exact (E.weight F _).add_mem he hd

variable {E F} (h : E.Tests F l X z t)
include h

theorem Tests.expand_limit (hy : ∀ᶠ x in (l:Filter α), X x-T ∈ E.weight F k)
    {P D : α → Mat r} {B : Mat r} (hP : Tendsto P (l:Filter α) (𝓝 B))
    (hd : ∀ x, E.twist F T (z x) (t x) - P x - D x ∈ E.weight F (k-1))
    (hD : ∀ x, D x ∈ E.weight F k) :
    B ∈ E.filt F 0 ⊔ E.weight F k ∧
    ModLimit l (fun x => X x-T+D x) (E.filt F 0 ⊔ E.weight F (k-1)) (0-B) := by
  let W := E.filt F 0 ⊔ E.weight F (k-1)
  let U := E.filt F 0 ⊔ E.weight F k
  let Y := fun x => X x-T+D x
  have hw : W ≤ U := sup_le_sup le_rfl (E.mono F (by omega))
  have hf : ModLimit l Y W (0-B) :=
    ((h.untwist.mono le_sup_left).sub (ModLimit.of_tendsto hP)).congr <| hy.mono fun x hx =>
      Submodule.mem_sup_right (E.expand F hx (z x) (t x) (hd x))
  have hg : ModLimit l Y U 0 := ModLimit.of_mem <| hy.mono fun x hx =>
    Submodule.mem_sup_right ((E.weight F k).add_mem hx (hD x))
  have he := hg.unique (hf.mono hw)
  rw [sub_sub_cancel] at he
  exact ⟨he,hf⟩

end
end ZilberPink.Coordinates.SplitLimit.GradedEnd
