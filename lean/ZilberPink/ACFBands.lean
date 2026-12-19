import ZilberPink.ABWFrame

/-!
# Subgroups on bands of different lengths

A subgroup modulo a power of two is represented by
its inverse image. Embedding a shorter band into a
wider one multiplies its representatives by a power
of two. These constructions commute with the action.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace SubspaceDetection

open ShortRows

variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

def thick (D : Submodule R E) (h : ℕ) := D ⊔ multiples E h

def scale (D : Submodule R E) (s : ℕ) := D.map ((2:R)^s • LinearMap.id)

def band (D : Submodule R E) (j h : ℕ) := thick (scale D (h-j)) h

def moved (A : Action Γ E) (g : Γ) (D : Submodule R E) := D.map (A.ρ g).toLinearMap

theorem band_mem (D : Submodule R E) (j h : ℕ) {v : E} (hv : v ∈ D) :
    (2:R)^(h-j) • v ∈ band D j h := Submodule.mem_sup_left ⟨v,hv,rfl⟩

theorem band_thick (D : Submodule R E) {j h : ℕ} (hj : j ≤ h) :
    band (thick D j) j h = band D j h := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (Submodule.map_mono le_sup_left) _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
  change (2:R)^(h-j) • (y + (2:R)^j • z) ∈ band D j h
  rw [smul_add,smul_smul,← pow_add,Nat.sub_add_cancel hj]
  exact (band D j h).add_mem (band_mem _ _ _ hy) (Submodule.mem_sup_right ⟨z,rfl⟩)

theorem band_le_thick (D : Submodule R E) (j h : ℕ) : band D j h ≤ thick D h :=
  sup_le_sup_right (by rintro _ ⟨x,hx,rfl⟩; exact D.smul_mem _ hx) _

variable (A : Action Γ E) (g : Γ) (D : Submodule R E)

theorem moved_multiples (h : ℕ) : moved A g (multiples E h) = multiples E h := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact map_multiples _ hx
  intro v hv
  exact ⟨(A.ρ g).symm v,map_multiples (A.ρ g).symm.toLinearMap hv,(A.ρ g).apply_symm_apply v⟩

theorem moved_thick (h : ℕ) : moved A g (thick D h) = thick (moved A g D) h := by
  unfold moved thick
  rw [Submodule.map_sup,show (multiples E h).map _ = _ from moved_multiples A g h]

theorem moved_scale (s : ℕ) : moved A g (scale D s) = scale (moved A g D) s := by
  unfold moved scale
  rw [← Submodule.map_comp,← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun x => (A.ρ g).map_smul ((2:R)^s) x

theorem moved_band (j h : ℕ) : moved A g (band D j h) = band (moved A g D) j h := by
  unfold band
  rw [moved_thick,moved_scale]

theorem moved_eq (hs : A.Stable D) : moved A g D = D := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hs g x hx
  intro x hx
  refine ⟨A.ρ g⁻¹ x,hs _ _ hx,?_⟩
  rw [map_inv]
  exact (A.ρ g).apply_symm_apply _

theorem moved_saturated (hs : saturation D ≤ D) : saturation (moved A g D) ≤ moved A g D := by
  rintro x ⟨c,hc,y,hy,he⟩
  refine ⟨(A.ρ g).symm x,hs ⟨c,hc,?_⟩,(A.ρ g).apply_symm_apply _⟩
  rw [← map_smul,← he]
  exact ((A.ρ g).symm_apply_apply y).symm ▸ hy

end SubspaceDetection

end
end ZilberPink.DyadicOrbit
