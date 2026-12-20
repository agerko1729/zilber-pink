import ZilberPink.NeatMarkerGroup
import ZilberPink.NeatMarkerSlopes
import ZilberPink.SpecialComponent

/-!
# An independent elliptic parameter avoiding any countable set

There are uncountably many distinct purely imaginary slopes.
Only countably many rational matrix groups are possible.
-/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates Set
noncomputable section

theorem exists_freeAxis {r : ℕ} (a : Fin r → ℤ) {B : Mat r} (hB : B.det ≠ 0)
    {D : Set ℂ} (hD : D.Countable) :
    ∃ s ∉ D, lam s ≠ 0 ∧ lam s ≠ 1 ∧ FreeAxis (joint a B (slope s)) := by
  let I := {G : Set (Mat (2+r)) | RationalGroup G}
  letI : Countable I := (countable_rationalGroups (2+r)).to_subtype
  let T := fun G : I => {z ∈ slopes D | joint a B z = G.val}
  have ht : slopes D ⊆ ⋃ G, T G := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨_,rational_joint a hB hz.1⟩,hz,rfl⟩
  obtain ⟨G,hG⟩ : ∃ G, (T G).Infinite := by
    by_contra! hn
    exact not_countable_slopes hD ((countable_iUnion fun G => (hn G).countable).mono ht)
  obtain ⟨x,hx⟩ := hG.nonempty
  obtain ⟨y,hy,hy'⟩ := (hG.diff (finite_singleton x)).nonempty
  obtain ⟨z,hz,hz'⟩ := (hG.diff ((finite_singleton y).insert x)).nonempty
  have ha : FreeAxis G.val := by
    apply axes_of_three G.property a hB (x := x) (y := y) (z := z)
      (fun h => hy' h.symm) (fun h => hz' (Or.inl h.symm)) (fun h => hz' (Or.inr h.symm))
    intro t ht'
    have hm : t ∈ T G := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)) ht'
    exact ⟨hm.1.1,hm.1.2.1,hm.2⟩
  obtain ⟨s,hs,h₀,h₁,he⟩ := hx.1.2.2
  exact ⟨s,hs,h₀,h₁,by rw [he,hx.2];exact ha⟩

end
end ZilberPink.Legendre.NeatMarker
