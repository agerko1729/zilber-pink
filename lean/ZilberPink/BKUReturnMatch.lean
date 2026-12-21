import ZilberPink.BKUReturnLocal
import ZilberPink.JointDominanceLoops

/-!
# Non-diagonal return pairs near a fixed flag

A rational return that fixes one flag but acts nontrivially
arbitrarily close to it produces pairs of distinct base
points. Both coordinates can avoid the center.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter ComplexGerms
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    (ha : V.data.a (whole X) = 1) (x : X) (e : RationalChange r)
    (he : e.l ∈ V.genericGroup x)
    (hfix : ∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p)
    (hm : ¬ M.Near x (fun y => ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x y) p))

include hs ha he hfix hm in
theorem frequently_matching_of_return :
    ∃ᶠ t in 𝓝 ((M.segre M).point ⟨x,x⟩),
      let u := (M.segre M).value t
      u.fst ≠ u.snd ∧ u.fst ≠ x ∧ u.snd ≠ x ∧ u.fst ∈ V.patch x ∧ u.snd ∈ V.patch x ∧
      ∀ p, step V.label (e.l * V.H x u.fst) p = step V.label (V.H x u.snd) p := by
  intro h
  have ht := (M.segrePoints M).continuous.tendsto (M.point x,M.point x)
  obtain ⟨A,hA,B,hB,hbad⟩ := mem_nhds_prod_iff.mp (ht.eventually h)
  have hp := V.openPatch x x (V.covers x)
  have hb : M.Near x fun z => M.point z ∈ B ∧ z ∈ V.patch x :=
    ((M.eventually_point_iff x (· ∈ B)).mp hB).and hp
  have hh := V.near_matching_of_return hs ha x e he hfix hm hb
  apply hm
  refine (((M.eventually_point_iff x (· ∈ A)).mp hA).and (hp.and hh)).mono ?_
  rintro y ⟨hy,hyp,z,⟨hz,hzp⟩,hk⟩
  by_cases hxy : y = x
  · subst y; exact hfix
  by_cases hyz : y = z
  · subst z; exact hk
  by_cases hxz : z = x
  · subst z
    intro p
    have heq := step_mul_congr e.v ((hk p).trans (hfix p).symm)
    simp only [←mul_assoc,e.vl,one_mul] at heq
    exact (hk p).trans heq.symm
  exact (hbad (show (M.point y,M.point z) ∈ A ×ˢ B from ⟨hy,hz⟩) ⟨hyz,hxy,hxz,hyp,hzp,hk⟩).elim

end
end ZilberPink.Coordinates.Variation
