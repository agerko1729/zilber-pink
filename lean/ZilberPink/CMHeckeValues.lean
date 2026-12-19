import ZilberPink.CMHeckeProduct
import ZilberPink.LegendreModularOrbits

/-!
# Galois action on the multiset of values at determinant N
-/

namespace ZilberPink.Legendre.CM

open Delta Polynomial
noncomputable section

def heckeValues (N : ℕ) (z : ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Rep N)).val.map fun A => J (frac A.mat z)

private theorem roots_prod {I : Type} [Fintype I] (f : I → ℂ) :
    (∏ i, (X-C (f i))).roots = Finset.univ.val.map f := by
  rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero (f i)))]
  simp only [roots_X_sub_C,Multiset.bind_singleton]

theorem map_heckeValues {N : ℕ} (hN : 0 < N) {σ : ℂ ≃+* ℂ} {z w : ℂ} (hz : 0 < z.im)
    (hw : 0 < w.im) (he : σ (J z) = J w) : (heckeValues N z).map σ = heckeValues N w := by
  have hp : (∏ A : Rep N, (X-C (σ (J (frac A.mat z))))) =
      ∏ A : Rep N, (X-C (J (frac A.mat w))) := by
    apply Polynomial.funext
    intro c
    have ht := map_heckeProduct hN (σ.symm c) hz hw he
    simp only [heckeProduct,map_prod,map_sub,RingEquiv.apply_symm_apply] at ht
    simpa only [eval_prod,eval_sub,eval_X,eval_C] using ht
  have hh := congrArg Polynomial.roots hp
  simpa only [roots_prod,heckeValues,Multiset.map_map,Function.comp_def] using hh

theorem mem_heckeValues {N : ℕ} (hN : 0 < N) {z c : ℂ} (hz : 0 < z.im) :
    c ∈ heckeValues N z ↔ ∃ A : MatZ, A.det = N ∧ J (frac A z) = c := by
  rw [heckeValues,Multiset.mem_map]
  constructor
  · rintro ⟨A,_,h⟩
    exact ⟨A.mat,A.det,h⟩
  rintro ⟨A,hA,h⟩
  obtain ⟨B,g,hg⟩ := Rep.exists_of_det hN A hA
  rw [hg,modular_J.frac_mul g (B.det_pos hN) hz] at h
  exact ⟨B,Finset.mem_univ B,h⟩

/-- The modular correspondence in the classical j-coordinate.
All integral matrices of determinant N are included. -/
def Correspondence (N : ℕ) (x y : ℂ) : Prop :=
  ∃ z : ℂ, 0 < z.im ∧ J z+768=x ∧ ∃ A : MatZ, A.det=N ∧ J (frac A z)+768=y

theorem Correspondence.map {N : ℕ} {x y : ℂ} (h : Correspondence N x y) (hN : 0 < N)
    (σ : ℂ ≃+* ℂ) : Correspondence N (σ x) (σ y) := by
  obtain ⟨z,hz,rfl,A,hA,rfl⟩ := h
  obtain ⟨u,h₀,h₁,hu⟩ := exists_jInvariant (σ (J z)+768)
  let w := (Patch.pick u).value u
  have hw : 0 < w.im := (Patch.pick u).positive_value (Patch.covers h₀ h₁)
  have he : σ (J z) = J w := add_right_cancel (hu.symm.trans (J_patch _ (Patch.covers h₀ h₁)).symm)
  have ht := (mem_heckeValues hN hz).mpr ⟨A,hA,rfl⟩
  have hm : σ (J (frac A z)) ∈ heckeValues N w := by
    rw [← map_heckeValues hN hz hw he]
    exact Multiset.mem_map.mpr ⟨_,ht,rfl⟩
  obtain ⟨B,hB,hb⟩ := (mem_heckeValues hN hw).mp hm
  exact ⟨w,hw,by rw [map_add,map_ofNat,he],B,hB,by rw [map_add,map_ofNat,hb]⟩

theorem correspondence_map_iff {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (x y : ℂ) :
    Correspondence N (σ x) (σ y) ↔ Correspondence N x y :=
  ⟨fun h => by simpa using h.map hN σ.symm,fun h => h.map hN σ⟩

end
end ZilberPink.Legendre.CM
