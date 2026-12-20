import ZilberPink.HodgeResidueExtension
import ZilberPink.ACHLift

/-! A logarithmic frame in the reference lattice of a variation along a punctured disk. -/

namespace ZilberPink.Coordinates.Variation

open Set Filter Matrix NormedSpace HodgeMinors Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}

private theorem form_of_monodromy (h : T ∈ V.monodromyGroup x) :
    T.l.conjTranspose * formMatrix (V.Q x) * T.l = formMatrix (V.Q x) := by
  have he : T.l.conjTranspose = T.l.transpose := by
    ext i j
    obtain ⟨q,hq⟩ := T.l_rat j i
    change star (T.l j i) = T.l j i
    simp [← hq]
  obtain ⟨γ,hγ⟩ := h
  have ht := (pairing_isometry_iff (V.Q x) (V.Q x) _).mp (V.transportChange_isometry γ)
  rw [hγ] at ht
  rw [he,mul_assoc]
  simpa only [transpose_mul,transpose_transpose] using congrArg Matrix.transpose ht

structure LogPuncture (p : ℂ) (r : ℝ) (f : ℂ → X) (x : X) (T : RationalChange d) where
  D : Residue.Data T.l
  k : ℝ
  A : ℂ → RationalChange d
  flat : ∀ z ∈ upper, V.FlatAt x (f ∘ param p r k) A z
  shift : ∀ z ∈ upper, A (z + (stride k:ℂ)) = T⁻¹ * A z
  bounds : Residue.Puncture V.weight V.label (V.Q x) (V.flatFrame (f ∘ param p r k) A) k D

theorem exists_logPuncture (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    Nonempty (V.LogPuncture p r f x
      (V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ))) := by
  let δ := (γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ
  let T := V.transportChange δ
  obtain ⟨m,hm,ht⟩ := V.holomorphicDisk_based_quasiUnipotent hf hr hr' γ.symm
    (ProjectiveModel.holomorphicTurn hf hr hr') (fun _ => rfl)
  rw [Path.symm_symm] at ht
  obtain ⟨D,_⟩ := Residue.exists_data hm (show IsNilpotent (T.l^m-1) from ⟨d,ht⟩)
  obtain ⟨k,A,hk,hA⟩ := V.exists_halfplane_marking hf hr hr' γ
  let H := V.flatFrame (f ∘ param p r k) A
  have hs (j : ℕ) (z : ℂ) (hz : z ∈ upper) : T.l^j * H (z+((j * stride k:ℝ):ℂ)) = H z := by
    have hu := (hA z hz).2.2 j
    change A _ = (T^j)⁻¹ * A z at hu
    simp only [H,flatFrame,Function.comp_apply,DiskMetric.parameter_period p hk,hu,
      ← RationalChange.pow_l,RationalChange.mul_l,RationalChange.inv_l]
    rw [← mul_assoc,← mul_assoc,RationalChange.lv,one_mul]
  have hT : T^D.m ∈ V.monodromyGroup x := (V.monodromyGroup x).pow_mem ⟨δ,rfl⟩ _
  refine ⟨D,k,A,fun z hz => (hA z hz).2.1,fun z hz => ?_,⟨hk,D.nilp,
    fun z hz => V.horizontalAt_of_flatAt (hA z hz).2.1 (hA z hz).1,?_,?_⟩,fun z hz => ?_⟩
  · simpa only [Nat.cast_one,one_mul,pow_one] using (hA z hz).2.2 1
  · rw [D.pow_exp]
    exact hs D.m
  · rw [D.pow_exp,← RationalChange.pow_l]
    exact V.form_of_monodromy hT
  simpa only [pow_one,Nat.cast_one] using hs 1 z hz

end
end ZilberPink.Coordinates.Variation
