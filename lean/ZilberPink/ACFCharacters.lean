import ZilberPink.ACFDepth
import ZilberPink.ABWFiniteBand

/-!
# Restricting characters to a shorter band

Killing the embedded subgroup is equivalent to
killing the original subgroup. For the full
coordinate summand the shortest nonzero killing
row has size at least the modulus.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) (F : Frame q) (J : Finset (Fin q))

variable {m h : ℕ} (Δ : Submodule R (Space q))

theorem band_le_of_le {D : Submodule R (Space q)} (hm : m ≤ h) (hD : Δ ≤ thick D m) :
    band Δ m h ≤ thick D h := by
  refine le_trans ?_ (band_le_thick D m h)
  rw [← band_thick D hm]
  exact sup_le_sup_right (Submodule.map_mono hD) _

theorem stable_band (hs : A.Stable Δ) : A.Stable (band Δ m h) := by
  intro g x hx
  have ht : moved A g (band Δ m h) = band Δ m h := by rw [moved_band,moved_eq _ _ _ hs]
  exact ht ▸ (show A.ρ g x ∈ moved A g (band Δ m h) from ⟨x,hx,rfl⟩)

theorem kills_iff (hm : m ≤ h) (v : Dual R (Space q)) :
    (∀ x ∈ band Δ m h, v x ∈ multiples R h) ↔ ∀ x ∈ Δ, v x ∈ multiples R m := by
  have ha : (2:R)^(h-m) * (2:R)^m = (2:R)^h := by rw [← pow_add,Nat.sub_add_cancel hm]
  constructor
  · intro he x hx
    obtain ⟨c,hc⟩ := he _ (band_mem _ _ _ hx)
    change (2:R)^h * c = v ((2:R)^(h-m) • x) at hc
    rw [map_smul,smul_eq_mul,← ha,mul_assoc] at hc
    exact ⟨c,mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hc⟩
  intro he x hx
  obtain ⟨_,⟨z,hz,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hx
  change v ((2:R)^(h-m) • z + y) ∈ multiples R h
  rw [map_add,map_smul]
  obtain ⟨a,hh⟩ := he z hz
  change (2:R)^m * a = v z at hh
  rw [← hh,smul_eq_mul,← mul_assoc,ha]
  exact Submodule.add_mem _ ⟨a,rfl⟩ (map_multiples v hy)

theorem character_band_iff (hm : m ≤ h) (f : ZVec q) :
    F.Character f J (band Δ m h) h ↔ F.Character f J Δ m :=
  and_congr_right fun _ => kills_iff Δ hm _

variable {F J} {f : ZVec q}

theorem full_character_bound (hc : F.Character f J (thick (F.space J) m) m) : 2^m ≤ maxHeight f := by
  obtain ⟨⟨j,hj,hn⟩,he⟩ := hc
  obtain ⟨c,hc⟩ := he _ (Submodule.mem_sup_left (F.vec_mem hj))
  change (2:R)^m * c = test (F.ambient f) (column (F.vec j)) at hc
  rw [test_column,Frame.ambient_pair] at hc
  have ht := (PadicInt.pow_p_dvd_int_iff _ _).mp (show (2:R)^m ∣ (f j:R) from ⟨c,hc.symm⟩)
  have hd : (2:ℕ)^m ∣ (f j).natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ht
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd).trans (Finset.le_sup (f := fun i => (f i).natAbs) (Finset.mem_univ j))

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
