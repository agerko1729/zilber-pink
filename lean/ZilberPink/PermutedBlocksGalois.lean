import ZilberPink.PermutedBlocksReal
import ZilberPink.PermutedBlocksSign

/-!
# Field automorphisms on the pair of simple ideals
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

def Takes (σ : ℂ ≃+* ℂ) (K : LieIdeal ℂ (D.movingLie ℂ)) : Prop :=
  ∀ v ∈ D.idealCoordinates J, σ ∘ v ∈ D.idealCoordinates K

theorem takes_or (hJ : IsAtom J) (σ : ℂ ≃+* ℂ) : Takes D J σ J ∨ Takes D J σ J.killingCompl := by
  by_cases h : J ≤ D.pullIdeal J σ
  · exact .inl (fun v hv => (D.mem_pullIdeal J σ v).mp (h hv))
  have hd := hJ.not_le_iff_disjoint.mp h
  right
  intro v hv
  apply J.mem_killingCompl.mpr
  intro w hw
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective w
  have he : σ ∘ (σ.symm ∘ u) = u := funext fun k => σ.apply_symm_apply _
  have hu : σ.symm ∘ u ∈ D.idealCoordinates (D.pullIdeal J σ) :=
    (D.mem_pullIdeal J σ _).mpr (by rwa [he])
  change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ u) (D.movingLieEquiv ℂ (σ ∘ v)) = 0
  rw [← D.killing_eq,←he,killing_aut,D.killing_eq]
  exact (congrArg σ (FrickeIdeal.killing_disjoint hd.symm hu hv)).trans (map_zero σ)

theorem takes_exclusive (hs : D.s = 6) (σ : ℂ ≃+* ℂ) (K : LieIdeal ℂ (D.movingLie ℂ)) (hk : IsAtom K)
    (ha : Takes D J σ K) (hb : Takes D J.killingCompl σ K) : False := by
  have ht : D.idealCoordinates K = ⊤ := by
    refine top_unique fun v _ => ?_
    have hv : σ.symm ∘ v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
      rw [ideal_sup_complement]; trivial
    obtain ⟨u,hu,w,hw,h⟩ := Submodule.mem_sup.mp hv
    have he : (σ ∘ u) + (σ ∘ w) = v := by
      funext k
      change σ (u k) + σ (w k) = v k
      rw [←map_add,show u k + w k = σ.symm (v k) from congrFun h k,σ.apply_symm_apply]
    exact he ▸ (D.idealCoordinates K).add_mem (ha _ hu) (hb _ hw)
  have hd := atom_three D K (by omega) hk
  rw [ht,finrank_top,finrank_pi,Fintype.card_fin] at hd
  omega

theorem takes_pair (hs : D.s = 6) (hj : IsAtom J) (σ : ℂ ≃+* ℂ) :
    Takes D J σ J ∧ Takes D J.killingCompl σ J.killingCompl ∨
    Takes D J σ J.killingCompl ∧ Takes D J.killingCompl σ J := by
  have hk := compl_atom D J hs hj
  have h := takes_or D J.killingCompl hk σ
  rw [double_compl D J hs hj] at h
  rcases takes_or D J hj σ with a|a <;> rcases h with b|b
  · exact .inl ⟨a,b⟩
  · exact (takes_exclusive D J hs σ _ hj a b).elim
  · exact (takes_exclusive D J hs σ _ hk a b).elim
  · exact .inr ⟨a,b⟩

theorem map_apply_vec (σ : ℂ ≃+* ℂ) (A : Mat r) (v : Vec r) :
    (A.map σ).mulVec (σ ∘ v) = σ ∘ A.mulVec v :=
  (funext (σ.toRingHom.map_mulVec A v)).symm

variable {D J} {A : Mat D.s}

theorem Signs.map_sign (h : Signs D J A) (hs : D.s = 6) (hj : IsAtom J) (σ : ℂ ≃+* ℂ) :
    A.map σ = A ∨ A.map σ = -A := by
  have hp (v : Vec D.s) (hv : σ.symm ∘ v ∈ D.idealCoordinates J) : (A.map σ).mulVec v = v := by
    have he := map_apply_vec σ A (σ.symm ∘ v)
    rwa [h.1 _ hv,show σ ∘ (σ.symm ∘ v) = v from funext fun k => σ.apply_symm_apply _] at he
  have hn (v : Vec D.s) (hv : σ.symm ∘ v ∈ D.idealCoordinates J.killingCompl) : (A.map σ).mulVec v = -v := by
    have he := map_apply_vec σ A (σ.symm ∘ v)
    rw [h.2 _ hv,show σ ∘ (σ.symm ∘ v) = v from funext fun k => σ.apply_symm_apply _] at he
    exact he.trans (by ext; simp)
  rcases takes_pair D J hs hj σ.symm with ⟨a,b⟩|⟨a,b⟩
  · exact .inl (ext_ideal D J (fun u hu => (hp _ (a _ hu)).trans (h.1 _ hu).symm)
      (fun u hu => (hn _ (b _ hu)).trans (h.2 _ hu).symm))
  exact .inr (ext_ideal D J (fun u hu => by rw [hn _ (a _ hu),neg_mulVec,h.1 _ hu])
    (fun u hu => by rw [hp _ (b _ hu),neg_mulVec,h.2 _ hu,neg_neg]))

theorem Signs.takes (h : Signs D J A) {σ : ℂ ≃+* ℂ} (he : A.map σ = A) : Takes D J σ J := by
  intro v hv
  apply (h.plus_iff _).mp
  rw [←he,map_apply_vec,h.1 _ hv]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
