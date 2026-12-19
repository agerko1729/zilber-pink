import ZilberPink.ACFDepth

/-!
# A quotient row surjects onto the initial digits

Once a transversal coefficient attains the last stable
depth, one fixed group element and coordinate row work
for all deeper levels on every sufficiently wide band.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) (F : Frame q) (J : Finset (Fin q))

variable {A F J} {l : ℕ}

theorem kills_band {j h : ℕ} {i : Fin q} (hi : i ∉ J) :
    (band (F.space J) j h).map (F.eval i) ≤ multiples R h := by
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,hx⟩ := (mem_thick F J).mp (band_le_thick _ _ _ hv) i hi
  exact ⟨x,hx.symm⟩

theorem LastDepth.exposed (hl : LastDepth A F J l) :
    ∃ g, ∃ i ∉ J, ∀ s h, l+s ≤ h →
      (moved A g (band (F.space J) (l+s) h)).map (F.eval i) = multiples R (h-s) := by
  obtain ⟨g,i,hi,j,hj,hn,he⟩ := hl.entry
  refine ⟨g,i,hi,fun s h hh => ?_⟩
  have hf : (2:R)^(h-(l+s)) * (2:R)^l = (2:R)^(h-s) := by rw [← pow_add,show h-(l+s)+l = h-s by omega]
  rw [moved_band]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
    change F.eval i ((2:R)^(h-(l+s)) • A.ρ g v + y) ∈ multiples R (h-s)
    rw [map_add,map_smul]
    obtain ⟨z,hz⟩ := (mem_thick F J).mp (hl.stable g v (Submodule.mem_sup_left hv)) i hi
    rw [hz,smul_eq_mul,← mul_assoc,hf]
    exact Submodule.add_mem _ ⟨z,rfl⟩ (multiples_antitone (Nat.sub_le _ _) (map_multiples (F.eval i) hy))
  have hd : transverse A F g i j ∣ (2:R)^l := by
    apply (digit_dvd _ hn _).mp
    rw [he]
  obtain ⟨c,hc⟩ := hd
  let v := A.ρ g (column (F.vec j))
  have hv : v ∈ moved A g (F.space J) := ⟨_,F.vec_mem hj,rfl⟩
  rintro _ ⟨z,rfl⟩
  refine ⟨(2:R)^(h-(l+s)) • ((c*z) • v),band_mem _ _ _ (Submodule.smul_mem _ _ hv),?_⟩
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (c*z),← mul_assoc (F.eval i v)]
  change (2:R)^(h-(l+s)) * (transverse A F g i j * c * z) = (2:R)^(h-s)*z
  rw [← hc,← mul_assoc,hf]

theorem LastDepth.separated (hl : LastDepth A F J l) {s h : ℕ} (hs : 0 < s) (hh : l+s ≤ h) :
    ∃ g, moved A g (band (F.space J) (l+s) h) ≠ band (F.space J) (l+s) h := by
  obtain ⟨g,i,hi,he⟩ := hl.exposed
  refine ⟨g,fun hx => ?_⟩
  have ht := he s h hh
  rw [hx] at ht
  have hw : multiples R (h-s) ≤ multiples R h := by rw [← ht]; exact kills_band hi
  obtain ⟨u,hu⟩ := hw (show (2:R)^(h-s) ∈ multiples R (h-s) from ⟨1,mul_one _⟩)
  have hv : (2:R)^h ∣ (↑((2:ℤ)^(h-s)):R) := by rw [Int.cast_pow,Int.cast_ofNat]; exact ⟨u,hu.symm⟩
  have hd := (PadicInt.pow_p_dvd_int_iff _ _).mp hv
  have ha : 2^h ∣ (2:ℕ)^(h-s) := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  have hb := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (pow_pos (by decide) (h-s)) ha)
  omega

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
