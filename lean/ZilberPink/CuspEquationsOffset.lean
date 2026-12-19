import ZilberPink.ComparableEndsLayers

/-!
# Rigidity of the limiting logarithmic offset

For a real vector in weight zero, if a translated vector belongs
to the limiting middle Hodge step, the offset is uniquely determined
modulo the annihilator. The same rigidity holds infinitesimally.
-/

namespace ZilberPink.Coordinates.JointCusp.Grading

open Matrix WeightEstimate

variable {r k : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B M : Mat r} {D : Chains M} {N : Fin k → Mat r}
    {v : Vec r} {b z : Vec k} (h : Grading D w a B N) (hw : w = 2*p) (hv : star v = v) (ht : v ∈ D.level 0)
    (hb : (action N b).mulVec v ∈ stepSpace a B p)

include h hw hv ht hb

private theorem kill
    (hf : ∀ j : ℤ, j ≤ -2 → direction N v z ∈ D.level j → direction N v z ∈ stepSpace a B p ⊔ D.level (j-1)) :
    direction N v z = 0 := by
  obtain ⟨Q,C,hB,h'⟩ := h.lim.split
  have aux (n : ℕ) : direction N v z ∈ D.level (0-2-(n:ℤ)) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,sub_zero]
      exact h.lower_weight z ht
    | succ n ih =>
      let j := 0-2-(n:ℤ)
      have hj : j ≤ -2 := by unfold j;omega
      have hu : direction N v (star z) ∈ D.level j := by
        rw [h.logs.star_direction hv]
        exact SplitLimit.level_star D hB.n.1 ih
      have hs := h.transferred (b := b) (z := star z) (Submodule.mem_sup_left hb) hu
      change direction N v (star z) ∈ _ at hs
      rw [h.logs.star_direction hv] at hs
      rw [show 0-2-(↑(n+1):ℤ) = j-1 by unfold j;omega]
      exact hB.prev D h' ih (hf j hj ih) hs (by omega)
  obtain ⟨n,hn⟩ := D.exists_bottom
  have hx := D.level_mono (show 0-2-(n:ℤ) ≤ -(n:ℤ)-1 by omega) (aux n)
  rwa [hn,Submodule.mem_bot] at hx

theorem offset_unique (hz : (action N z).mulVec v ∈ stepSpace a B p) : direction N v (z-b) = 0 := by
  refine h.kill hw hv ht hb fun j hj hu => ?_
  have he := h.linearize (u := v) (b := b) (z := z-b) (show v-v ∈ D.level j by simp) hu
  rw [add_sub_cancel,sub_self,zero_add] at he
  let S := stepSpace a B p ⊔ D.level (j-1)
  have he' : (action N z).mulVec v - (action N b).mulVec v - direction N v (z-b) ∈ S :=
    Submodule.mem_sup_right (D.level_mono (by omega) he)
  simpa only [sub_sub_cancel] using S.sub_mem (Submodule.mem_sup_left ((stepSpace a B p).sub_mem hz hb)) he'

theorem offset_injective (hz : (action N b).mulVec (direction N v z) ∈ stepSpace a B p) : direction N v z = 0 := by
  refine h.kill hw hv ht hb fun j hj hu => ?_
  have hd := h.difference (h.lower_weight b hu)
  let S := stepSpace a B p ⊔ D.level (j-1)
  have he : (action N b).mulVec (direction N v z) - direction N v z ∈ S := Submodule.mem_sup_right (D.level_mono (by omega) hd)
  simpa only [sub_sub_cancel] using S.sub_mem (Submodule.mem_sup_left hz) he

end ZilberPink.Coordinates.JointCusp.Grading
