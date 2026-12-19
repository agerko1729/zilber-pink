import ZilberPink.ComparableEndsOffsets
import ZilberPink.ComparableEndsTests

/-!
# A stabilized vector and logarithmic correction on a weight quotient

The correction has a finite limit. The remaining logarithms
annihilate the stabilized vector modulo lower weights.
-/

namespace ZilberPink.Coordinates.JointCusp

open Filter Matrix WeightEstimate WeightDescent
open scoped Topology

variable {α : Type} {l : Ultrafilter α} {r k : ℕ} {w p j : ℤ} {a : Fin r → ℤ}
    {M B : Mat r} {D : Chains M} {N : Fin k → Mat r}
    {x : α → Vec r} {z : α → Vec k}

structure Layer (D : Chains M) (N : Fin k → Mat r) (l : Ultrafilter α)
    (x : α → Vec r) (z : α → Vec k) (j : ℤ) where
  u : Vec r
  real : star u = u
  top : u ∈ D.level 0
  c : α → Vec k
  b : Vec k
  limit : Tendsto c (l:Filter α) (𝓝 b)
  stable : ∀ᶠ i in (l:Filter α), x i-u ∈ D.level j ∧ direction N u (z i-c i) ∈ D.level j

namespace Grading

variable (h : Grading D w a B N)
include h

theorem first_layer (hi : ∀ᶠ i in (l:Filter α), Integral (x i)) (hw : ∀ᶠ i in (l:Filter α), x i ∈ D.level 0)
    {C : ℝ} (hc : ∀ᶠ i in (l:Filter α), ‖D.keep (-1) (x i)‖ ≤ C) : Nonempty (Layer D N l x z (-1)) := by
  obtain ⟨u,hu⟩ := D.keep_constant h.rational hi hc
  obtain ⟨i,hi,hw,he⟩ := (hi.and (hw.and hu)).exists
  refine ⟨⟨x i,hi.real,hw,fun _ => 0,0,tendsto_const_nhds,?_⟩⟩
  filter_upwards [hu] with t ht
  exact ⟨D.keep_eq.mp (ht.trans he.symm),D.level_mono (show 0-2 ≤ -1 by omega) (h.lower_weight _ hw)⟩

theorem layer_limit (hj : j < 0) (L : Layer D N l x z j)
    (hf : D.Tests (l:Filter α) a B p (fun i => (action N (z i)).mulVec (x i))) :
    (action N L.b).mulVec L.u ∈ stepSpace a B p ⊔ D.level j := by
  have ht := ((D.keep j).continuous.tendsto _).comp (((h.logs.continuous_action L.u).tendsto _).comp L.limit)
  apply (D.keep_mem_iff le_sup_right).mp
  apply hf j hj (fun _ => 1) 1 tendsto_const_nhds
  refine ht.congr' ?_
  filter_upwards [L.stable] with i hi
  simp only [Function.comp_apply,one_smul]
  symm
  apply D.keep_eq.mpr
  have hh := h.linearize (b := L.c i) (z := z i-L.c i) hi.1 hi.2
  rw [add_sub_cancel] at hh
  have he := (D.level j).add_mem (D.level_mono (by omega) hh) ((D.level j).add_mem hi.1 hi.2)
  change _ - (x i-L.u+direction N L.u (z i-L.c i)) + (x i-L.u+direction N L.u (z i-L.c i)) ∈ D.level j at he
  rwa [sub_add_cancel] at he

theorem opposite_difference {u v : Vec r} {b y : Vec k} (hu : star u = u)
    (hv : star v = v) (hw : u ∈ D.level 0) (hl : (action N b).mulVec u ∈ stepSpace a B p ⊔ D.level j)
    (hy : direction N u y ∈ D.level j) :
    let U := v + direction N u y
    U - star U ∈ stepSpace a B (if j = -1 then p else p-1) ⊔ D.level (j-1) := by
  dsimp only
  rw [star_add,hv,← h.logs.star_direction hu,add_sub_add_left_eq_sub]
  by_cases he : j = -1
  · subst j
    apply Submodule.mem_sup_right
    rw [show (-1:ℤ)-1 = 0-2 by omega]
    change (generator N y).mulVec u - (generator N (star y)).mulVec u ∈ D.level (0-2)
    exact (D.level (0-2)).sub_mem (h.lower_weight y hw) (h.lower_weight (star y) hw)
  rw [if_neg he]
  have hd : direction N u (star y) ∈ D.level j := by
    rw [h.logs.star_direction hu]
    exact SplitLimit.level_star D (h.rational (starRingAut (R := ℂ))) hy
  exact (stepSpace a B (p-1) ⊔ D.level (j-1)).sub_mem (h.transferred (z := y) hl hy) (h.transferred (z := star y) hl hd)

end Grading
end ZilberPink.Coordinates.JointCusp
