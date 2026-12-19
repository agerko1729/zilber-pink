import ZilberPink.ACCGenerated
import ZilberPink.DyadicIndexDetection

/-!
# A polynomial orbit-index bound from Lie generators

For fixed matrix size and coefficient degree the exponent
is uniform over all connected rational groups. The input
height bounds integral generators of the complex Lie space.
No small group generators or arithmetic action are assumed.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set Filter DyadicOrbit.MatrixRows DyadicOrbit.ShortRows
noncomputable section

private structure Datum (r : ℕ) where
  G : Set (Mat r)
  rational : RationalGroup G
  connected : IsPreconnected G
  height : ℕ
  bound : LieBound rational height

private theorem uniform_datum (r d : ℕ) :
    ∃ n : ℕ, ∀ a : Datum r, BoundedIndexAndBasis (representation (group a.rational 2)) d ((2+a.height)^n) := by
  classical
  by_contra! h
  choose a ha using h
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hi : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let u := fun i => (2+(a i).height)^i
  have hu : Tendsto u (I : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [(eventually_ge_atTop k).filter_mono hi] with i hki
    exact (hki.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
  have ht : Subpower I (fun i => (a i).height) u := by
    intro k
    filter_upwards [(eventually_ge_atTop k).filter_mono hi] with i hki
    exact (Nat.pow_le_pow_left (Nat.le_add_left _ 2) _).trans (Nat.pow_le_pow_right (by omega) hki)
  let m := fun i => Nat.clog 2 (u i)
  have hm : ∀ᶠ i in (I : Filter ℕ), u i ≤ 2^(m i) := Eventually.of_forall fun i => Nat.le_pow_clog (by decide) (u i)
  have hd := detection_of_lieBound (fun i => (a i).rational) (d := d) (m := m) hu ht
    (Eventually.of_forall fun i => ⟨(a i).connected,(a i).bound⟩)
  obtain ⟨hb,F,J,hF,hJ⟩ := hd.orbit_estimate hu hm (f := fun _ => Poly.initial r d)
    (Eventually.of_forall fun _ => rfl) (subpower_const hu _)
  obtain ⟨i,hj,hbi,hfi⟩ := (hJ.and ((hb 1).and (hF 1))).exists
  rw [pow_one] at hbi hfi
  apply ha i
  unfold BoundedIndexAndBasis
  rw [index_coefficients]
  exact ⟨hj.1,hbi,F i,hfi,J i,hj.2⟩

theorem polynomial_index_and_rows (r d : ℕ) :
    ∃ n : ℕ, ∀ {G : Set (Mat r)} (hG : RationalGroup G), IsPreconnected G →
      ∀ H : ℕ, LieBound hG H →
        BoundedIndexAndBasis (representation (group hG 2)) d ((2+H)^n) ∧ BoundedRows G d ((2+H)^n) := by
  obtain ⟨n,hn⟩ := uniform_datum r d
  refine ⟨n,fun {G} hG hc H hH => ?_⟩
  have h := hn ⟨G,hG,hc,H,hH⟩
  refine ⟨h,?_⟩
  obtain ⟨F,hF,J,hJ⟩ := h.2.2
  exact (boundedRows_of_orbitBasis hJ hG (equationsAgree hG hc le_rfl (by simp) d)).mono hF

end
end ZilberPink.Coordinates.PadicLie
