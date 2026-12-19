import ZilberPink.BelyiPass

/-!
# A monic relation over the polynomial parameter
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

theorem exists_monic (p : Polynomial ℂ) (hp : 0 < p.natDegree) :
    ∃ q : Polynomial (Polynomial ℂ), q.Monic ∧ ∀ z : ℂ, q.eval₂ (evalRingHom (p.eval z)) z = 0 := by
  let a := p.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hp))
  let f := p * C a
  have hm : f.Monic := monic_mul_leadingCoeff_inv (ne_zero_of_natDegree_gt hp)
  let g := f.map (C : ℂ →+* Polynomial ℂ)
  let t := X * C a
  have hh : 0 < g.natDegree := by
    rw [show g.natDegree = f.natDegree from hm.natDegree_map _, show f.natDegree = p.natDegree from natDegree_mul_C ha]
    exact hp
  refine ⟨g - C t,(hm.map _).sub_of_left (degree_lt_degree (by simpa only [natDegree_C] using hh)),?_⟩
  intro z
  have he : (evalRingHom (p.eval z)).comp C = RingHom.id ℂ := by ext; simp
  simp [g,f,t,eval₂_map,he]
  ring

end
end ZilberPink.Belyi
