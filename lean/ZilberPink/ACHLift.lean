import ZilberPink.ACHExtension
import ZilberPink.ACIDeck
import ZilberPink.ACIHeight

/-!
# The horizontal lift and a rational logarithm of its monodromy
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Matrix NormedSpace HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X}

private theorem loop_isometry (γ : Path (M.point x) (M.point x)) (m : ℕ) :
    let A := (V.transportChange γ).l ^ m
    A.conjTranspose * formMatrix (V.Q x) * A = formMatrix (V.Q x) := by
  let T := (V.transportChange γ).l
  let P := formMatrix (V.Q x)
  have hr : T.conjTranspose = T.transpose := by
    ext i j
    obtain ⟨q,hq⟩ := (V.transportChange γ).l_rat j i
    change star ((V.transportChange γ).l j i) = (V.transportChange γ).l j i
    simp [← hq]
  have he : T.conjTranspose * P * T = P := by
    have ht := (pairing_isometry_iff (V.Q x) (V.Q x) T).mp (V.transportChange_isometry γ)
    have hh := congrArg Matrix.transpose ht
    rw [hr,mul_assoc]
    simpa only [transpose_mul,transpose_transpose] using hh
  change (T^m).conjTranspose * P * T^m = P
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,conjTranspose_mul]
    calc
      _ = T.conjTranspose * ((T^m).conjTranspose * P * T^m) * T := by simp only [mul_assoc]
      _ = P := by rw [ih,he]

theorem exists_halfplane_twist (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    let T := V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)
    ∃ (m : ℕ) (N : Mat d) (k : ℝ) (A : ℂ → RationalChange d), 0 < m ∧
      exp N = T.l ^ m ∧ (∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) ∧
      (∀ z ∈ upper, V.FlatAt x (f ∘ param p r k) A z) ∧
      Halfplane V.weight V.label (V.Q x) (V.flatFrame (f ∘ param p r k) A) k m N := by
  let δ := (γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ
  let T := V.transportChange δ
  obtain ⟨m,hm,ht⟩ := V.holomorphicDisk_based_quasiUnipotent hf hr hr' γ.symm
    (ProjectiveModel.holomorphicTurn hf hr hr') (fun _ => rfl)
  rw [Path.symm_symm] at ht
  obtain ⟨N,hN,hE,_,hs⟩ := exists_nilpotent_log (show IsNilpotent (T.l^m-1) from ⟨d,ht⟩)
  have hE' : exp N = T.l^m := by simpa using hE
  obtain ⟨k,A,hk,hA⟩ := V.exists_halfplane_marking hf hr hr' γ
  refine ⟨m,N,k,A,hm,hE',?_,fun z hz => (hA z hz).2.1,hk,hN,
    fun z hz => V.horizontalAt_of_flatAt (hA z hz).2.1 (hA z hz).1,?_,?_⟩
  · intro σ
    apply hs
    have hu : σ.mapMatrix T.l = T.l := by
      ext i j
      obtain ⟨q,hq⟩ := T.l_rat i j
      change σ (T.l i j) = T.l i j
      rw [← hq,map_ratCast]
    rw [map_sub,map_one,map_pow,hu]
  · intro z hz
    have hu := (hA z hz).2.2 m
    change A _ = (T^m)⁻¹ * A z at hu
    simp only [flatFrame,Function.comp_apply,DiskMetric.parameter_period p hk,hu,hE',
      ← RationalChange.pow_l,RationalChange.mul_l,RationalChange.inv_l]
    rw [← mul_assoc,← mul_assoc,RationalChange.lv,one_mul]
  rw [hE']
  exact V.loop_isometry δ m

end ZilberPink.Coordinates.Variation
