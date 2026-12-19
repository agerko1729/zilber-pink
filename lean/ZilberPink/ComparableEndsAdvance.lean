import ZilberPink.ComparableEndsRecovery
import ZilberPink.ComparableEndsLayers

/-! # Descent to the next weight for several logarithms -/

namespace ZilberPink.Coordinates.JointCusp.Grading

open Filter Matrix WeightEstimate WeightDescent
open scoped Topology

variable {α : Type} {l : Ultrafilter α} {r k : ℕ} {w p j : ℤ} {a : Fin r → ℤ}
    {M B : Mat r} {D : Chains M} {N : Fin k → Mat r}
    {x : α → Vec r} {z : α → Vec k} {b : Vec k}
    (h : Grading D w a B N) (hw : w = 2*p)
    (hi : ∀ᶠ i in (l:Filter α), Integral (x i))
    (hz : Tendsto (fun i => z i + star (z i)) (l:Filter α) (𝓝 b))
    (hf : D.Tests (l:Filter α) a B p (fun i => (action N (z i)).mulVec (x i)))
    (hj : j < 0) (L : Layer D N l x z j)

include h hw hi hz hf hj L

private theorem next_limits :
    ∃ u v, Tendsto (fun i => D.keep (j-1) (x i)) (l:Filter α) (𝓝 u) ∧
      Tendsto (fun i => D.keep (j-1) (direction N L.u (z i-L.c i))) (l:Filter α) (𝓝 v) := by
  let q := if j = -1 then p else p-1
  have hq : q ≤ p := by unfold q;split <;> omega
  have ho : w+j < p+q := by unfold q;split <;> omega
  let X := fun i => x i-L.u
  let y := fun i => z i-L.c i
  let U := fun i => X i + direction N L.u (y i)
  let V := fun i => (action N (L.c i)).mulVec L.u
  have hx : ∀ᶠ i in (l:Filter α), star (X i) = X i := hi.mono fun i hi => by simp only [X,star_sub,hi.real,L.real]
  have hy : Tendsto (fun i => y i + star (y i)) (l:Filter α) (𝓝 (b - (L.b + star L.b))) := by
    refine (hz.sub (L.limit.add L.limit.star)).congr' (Eventually.of_forall fun i => ?_)
    simp only [y,star_sub]
    abel
  have hv : Tendsto V (l:Filter α) (𝓝 ((action N L.b).mulVec L.u)) :=
    ((h.logs.continuous_action L.u).tendsto _).comp L.limit
  have hh := h.layer_limit hj L hf
  have hu : ∀ᶠ i in (l:Filter α), U i ∈ D.level j ∧
      U i - star (U i) ∈ stepSpace a B q ⊔ D.level (j-1) ∧
      (action N (z i)).mulVec (x i) - V i - U i ∈ D.level (j-1) := by
    filter_upwards [L.stable,hx] with i hi hx
    refine ⟨(D.level j).add_mem hi.1 hi.2,h.opposite_difference L.real hx L.top hh hi.2,?_⟩
    have he := h.linearize (b := L.c i) (z := z i-L.c i) hi.1 hi.2
    rw [add_sub_cancel] at he
    exact D.level_mono (by omega) he
  obtain ⟨v,hv⟩ := Chains.Tests.recover D hf h.lim hj hq ho hv hu
  obtain ⟨u,v,hu,hv⟩ := h.logs.direction_split D (h.rational (starRingAut (R := ℂ))) L.real hx hy hv
  refine ⟨u+D.keep (j-1) L.u,v,?_,hv⟩
  simpa only [X,map_sub,sub_add_cancel] using hu.add_const (D.keep (j-1) L.u)

theorem next (hw' : ∀ᶠ i in (l:Filter α), x i ∈ D.level 0) : Nonempty (Layer D N l x z (j-1)) := by
  obtain ⟨u,v,hu,hv⟩ := h.next_limits hw hi hz hf hj L
  have hb := hu.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨_,hX⟩ := D.keep_constant h.rational hi (hb.mono fun _ hh => hh.le)
  obtain ⟨i,hi,hw',hL,he⟩ := (hi.and (hw'.and (L.stable.and hX))).exists
  let A := (D.keep (j-1)).toLinearMap.comp (direction N L.u)
  obtain ⟨s,c,hc,hc'⟩ := exists_offset A (f := fun i => z i - L.c i) hv
  refine ⟨⟨x i,hi.real,hw',fun t => L.c t + c t,L.b+s,L.limit.add hc,?_⟩⟩
  filter_upwards [hX] with t ht
  refine ⟨D.keep_eq.mp (ht.trans he.symm),?_⟩
  let y := z t-L.c t-c t
  have hh : (generator N y).mulVec L.u ∈ D.level (j-1) := D.keep_zero.mp (hc' t)
  have h' := (D.level (j-1)).add_mem (D.level_mono (show j-2 ≤ j-1 by omega) (h.lower_weight y hL.1)) hh
  rw [mulVec_sub,sub_add_cancel] at h'
  rw [sub_add_eq_sub_sub]
  exact h'

end ZilberPink.Coordinates.JointCusp.Grading
