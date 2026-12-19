import ZilberPink.CMHeckeValues
import ZilberPink.LegendreMatch

/-!
# The determinant correspondence at prescribed periods
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

theorem correspondence_iff_frac {N : ℕ} (hN : 0 < N) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Correspondence N (J z+768) (J w+768) ↔ ∃ A : MatZ, A.det=N ∧ frac A z = w := by
  constructor
  · rintro ⟨u,hu,he,B,hB,hf⟩
    have hd := map_heckeValues hN hu hz (σ := RingEquiv.refl _) (add_right_cancel he)
    have ht : J w ∈ heckeValues N z := by
      rw [← hd]
      exact Multiset.mem_map.mpr ⟨_,(mem_heckeValues hN hu).mpr ⟨B,hB,rfl⟩,add_right_cancel hf⟩
    obtain ⟨A,hA,ha⟩ := (mem_heckeValues hN hz).mp ht
    have hp : 0 < A.det := hA.symm ▸ Nat.cast_pos.mpr hN
    obtain ⟨g,hg⟩ := (J_eq_iff hw (frac_pos hp hz)).mp ha.symm
    exact ⟨(g:MatZ)*A,by rw [Matrix.det_mul,g.property,one_mul,hA],by rw [frac_mul _ hp hz,hg]⟩
  rintro ⟨A,hA,he⟩
  exact ⟨z,hz,rfl,A,hA,by rw [he]⟩

theorem frac_eq_iff_matches {A : MatZ} (hA : 0 < A.det) {z w : ℂ} (hz : 0 < z.im) :
    frac A z = w ↔ Matches (A.map (Int.castRingHom ℂ)) z w :=
  div_eq_iff (row_ne hA hz)

theorem correspondence_iff_matches {N : ℕ} (hN : 0 < N) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    Correspondence N (J z+768) (J w+768) ↔
      ∃ A : MatZ, A.det=N ∧ Matches (A.map (Int.castRingHom ℂ)) z w := by
  rw [correspondence_iff_frac hN hz hw]
  exact exists_congr fun A => and_congr_right fun hA => frac_eq_iff_matches (hA.symm ▸ Nat.cast_pos.mpr hN) hz

theorem correspondence_iff_periods {N : ℕ} (hN : 0 < N) {x y : ℂ} {i j : Patch}
    (hx : x ∈ i.region) (hy : y ∈ j.region) :
    Correspondence N (jInvariant x) (jInvariant y) ↔
      ∃ A : MatZ, A.det=N ∧ Matches (A.map (Int.castRingHom ℂ)) (i.value x) (j.value y) := by
  rw [← J_patch i hx,← J_patch j hy,correspondence_iff_matches hN (i.positive_value hx) (j.positive_value hy)]

end
end ZilberPink.Legendre.CM
