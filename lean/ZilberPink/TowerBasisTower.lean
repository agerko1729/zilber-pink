import ZilberPink.TowerBasisAdapted
import ZilberPink.MixedCuspSystem

/-! # A single basis adapted to a nested list of face filtrations -/

namespace ZilberPink.Coordinates.JointCusp.FaceSystem

open Module Set Filtered

variable {r k : ℕ} {N : Fin k → Mat r} (D : FaceSystem N)
    {T : List (Finset (Fin k))} {b c : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Finset (Fin k) → ℤ}

def Adapted (T : List (Finset (Fin k))) (b : Basis (Fin r) ℂ (Vec r)) (m : Fin r → Finset (Fin k) → ℤ) : Prop :=
  ∀ I ∈ T, AdaptedBasis b (D.chains I).level (fun i => m i I)

theorem Adapted.extend {D : FaceSystem N} (hb : D.Adapted T b m) (J : Finset (Fin k)) (hJ : ∀ I ∈ T, I ⊆ J) :
    ∃ c a, D.Adapted (T++[J]) c a := by
  classical
  let F := D.mixed J
  let S := fun i => range (fun j => F.projectWeight j (b i))
  have hs (i) : b i ∈ Submodule.span ℂ (S i) := by
    obtain ⟨s,he⟩ := F.exists_sum_weights
    rw [← he (b i)]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span (mem_range_self j)
  obtain ⟨c,hc⟩ := select_basis b S hs
  choose j hj using hc
  let a := fun i => Function.update (m i) J (j i)
  have ha : AdaptedBasis c (D.chains J).level (fun i => a i J) := by
    rw [← D.level]
    apply adapted_of_pure
    intro i
    rw [show a i J = j i from Function.update_self ..,← hj]
    exact F.projectWeight_mem _ _
  refine ⟨c,a,fun I hI => ?_⟩
  by_cases hi : I = J
  · subst I;exact ha
  have hI' : I ∈ T := by simpa [hi] using hI
  have he : (fun i => a i I) = (fun i => m i I) := by funext i; simp [a,hi]
  rw [he]
  apply (hb I hI').change (D.chains I).level_mono
  intro i
  rw [← hj]
  exact (D.morphism (hJ I hI')).cut_level _ _ _ ((hb I hI').column i)

theorem exists_adapted (ht : T.Pairwise (· ⊆ ·)) : ∃ b m, D.Adapted T b m := by
  induction T using List.reverseRecOn with
  | nil => exact ⟨Pi.basisFun ℂ (Fin r),0,by simp [Adapted]⟩
  | append_singleton T J ih =>
    obtain ⟨ht,_,hJ⟩ := List.pairwise_append.mp ht
    obtain ⟨b,m,hb⟩ := ih ht
    exact hb.extend J (fun I hI => hJ I hI J (by simp))

end ZilberPink.Coordinates.JointCusp.FaceSystem
