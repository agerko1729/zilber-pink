import ZilberPink.VolumeIntegral

/-!
# Submodularity of squared distance to a third lattice
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

theorem joined (x y z : X) :
    V.v ((x ⊔ y) ⊔ z) + V.v ((x ⊓ y) ⊔ z) ≤ V.v (x ⊔ z) + V.v (y ⊔ z) := by
  have he : (x ⊔ z) ⊔ (y ⊔ z) = (x ⊔ y) ⊔ z := by
    rw [sup_sup_sup_comm,sup_idem]
  have ht : (x ⊓ y) ⊔ z ≤ (x ⊔ z) ⊓ (y ⊔ z) := le_inf
    (sup_le_sup_right inf_le_left z) (sup_le_sup_right inf_le_right z)
  rw [← V.valuation (x ⊔ z) (y ⊔ z),he]
  exact add_le_add le_rfl (V.mono ht)

theorem F_submod (x y z : X) (s : ℝ) :
    V.F (x ⊔ y) z s + V.F (x ⊓ y) z s ≤ V.F x z s + V.F y z s := by
  simp only [F,gain,(V.sh s).map_sup,(V.sh s).map_inf]
  linarith only [V.joined (V.sh s x) (V.sh s y) z,V.valuation (V.sh s x) (V.sh s y)]

theorem U_sum_le {x y z w a b c d : X}
    (h : ∀ s, V.F x y s + V.F z w s ≤ V.F a b s + V.F c d s) (s : ℝ) :
    V.U x y s + V.U z w s ≤ V.U a b s + V.U c d s := by
  let f (t : ℝ) := V.U x y t + V.U z w t - (V.U a b t + V.U c d t)
  have hm : Monotone f := monotone_of_hasDerivAt_nonneg (fun t =>
    ((V.U_deriv x y t).add (V.U_deriv z w t)).sub ((V.U_deriv a b t).add (V.U_deriv c d t)))
    (fun t => by simp only [Pi.zero_apply]; linarith only [h t])
  obtain ⟨t,ht,hx,hy⟩ := ((eventually_ge_atTop s).and ((V.U_large x y).and (V.U_large z w))).exists
  have hh := hm ht
  unfold f at hh
  linarith only [hh,hx,hy,V.U_nonneg a b t,V.U_nonneg c d t]

theorem E_submod (x y z : X) : V.E (x ⊔ y) z + V.E (x ⊓ y) z ≤ V.E x z + V.E y z := by
  have h (s : ℝ) : V.F z (x ⊔ y) s + V.F z (x ⊓ y) s ≤ V.F z x s + V.F z y s := by
    linarith only [V.F_reverse z (x ⊔ y) s,V.F_reverse z (x ⊓ y) s,
      V.F_reverse z x s,V.F_reverse z y s,V.F_submod x y z (-s),V.valuation x y]
  unfold E
  linarith only [V.U_sum_le (V.F_submod x y z) 0,V.U_sum_le h 0]

end Volume

end
end ZilberPink.Transport
