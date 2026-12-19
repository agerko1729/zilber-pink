import ZilberPink.MixedCuspPowers
import ZilberPink.MixedCuspFace

/-! # The face weight filtrations and the morphisms from subfaces -/

namespace ZilberPink.Coordinates.JointCusp

open Matrix NormedSpace WeightEstimate

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : Vec k × Vec d → Mat r} {N : Fin k → Mat r}

structure FaceSystem (N : Fin k → Mat r) where
  chains : ∀ I, Chains (face N I)
  mixed : Finset (Fin k) → MixedFiltrations ℂ (Vec r)
  level : ∀ I, (mixed I).W = (chains I).level
  morphism : ∀ {I J}, I ⊆ J → (mixed J).Morphism (mixed J) (face N I).mulVecLin (-2) (-1)

theorem Pencils.exists_faceSystem (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hk : 0 < k) :
    Nonempty (FaceSystem N) := by
  let D (I) : Chains (face N I) := Classical.choice
    (exists_chains (hn.rational_ray (faceIndex I)) (nilpotent_generator hn.commute hn.nilp _))
  choose B hg using fun I => h.exists_face_grading hn hk I (D I)
  refine ⟨⟨D,fun I => (hg I).lim.mixed,fun _ => rfl,fun {I J} hIJ => ?_⟩⟩
  apply (hg J).lim.morphism (A := face N I) (hn.rational_ray (faceIndex I) (starRingAut (R := ℂ)))
  · rw [← face_selected hIJ]
    exact fun j _ hv => (hg J).lower_weight _ hv
  rw [← face_selected hIJ]
  exact fun p _ hv => (hg J).lower_step _ hv

namespace FaceSystem

variable (D : FaceSystem N) {I J : Finset (Fin k)}

noncomputable def cut (J : Finset (Fin k)) (j : ℤ) : Module.End ℂ (Vec r) :=
  (D.mixed J).cut {i | i.1 ≤ j}

theorem cut_mem (J : Finset (Fin k)) (j : ℤ) (v : Vec r) : D.cut J j v ∈ (D.chains J).level j := by
  rw [← D.level,(D.mixed J).W_eq]
  exact (D.mixed J).cut_mem _ _

theorem cut_id (J : Finset (Fin k)) (j : ℤ) {v : Vec r} (hv : v ∈ (D.chains J).level j) : D.cut J j v = v := by
  rw [← D.level,(D.mixed J).W_eq] at hv
  exact (D.mixed J).cut_id hv

theorem cut_level (hi : I ⊆ J) (j i : ℤ) {v : Vec r} (hv : v ∈ (D.chains I).level i) :
    D.cut J j v ∈ (D.chains I).level i := (D.morphism hi).cut_level _ _ _ hv

theorem cut_power (hi : I ⊆ J) (j : ℤ) (n : ℕ) (v : Vec r) :
    D.cut J j (((face N I)^n).mulVec v) = ((face N I)^n).mulVec (D.cut J (j+2*n) v) := by
  have he := ((D.morphism hi).power n).cut (U := {u | u.1 ≤ j+2*n}) (S := {u | u.1 ≤ j})
    (fun i _ => by change i ≤ j+2*n ↔ i+(n:ℤ)*(-2) ≤ j;omega)
  exact (DFunLike.congr_fun he v).symm

end FaceSystem
end ZilberPink.Coordinates.JointCusp
