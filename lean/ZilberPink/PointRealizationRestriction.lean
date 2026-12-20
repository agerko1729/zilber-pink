import ZilberPink.MVPullback

/-!
# Moving adjoints under arbitrary regular pullbacks

Algebraic monodromy may shrink. The moving adjoint upstairs
still embeds in the pullback of the original moving adjoint
in flat markings. This is the inclusion version of the
lattice comparison for finite coverings in `MVPullback`.
-/

namespace ZilberPink.Coordinates

variable {r s t : ℕ}

namespace IntegralEmbedding

variable (E : IntegralEmbedding r s) (F : IntegralEmbedding r t)

private def smaller (h : E.space ≤ F.space) : IntegralEmbedding t s where
  entry := F.retract * E.entry
  retract := E.retract * F.entry
  left_inv := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc F.entry, E.integral_project_inclusion F h, E.left_inv]

private theorem compatible_smaller (h : E.space ≤ F.space) {a : Fin r → ℤ} {b : Fin s → ℤ} {c : Fin t → ℤ}
    {C : Mat r} {D : Mat s} {B : Mat t} (he : E.Compatible a C b D) (hf : F.Compatible a C c B) :
    (E.smaller F h).Compatible c B b D := by
  intro z hz
  let K := (E.smaller F h).A
  have hk : F.A * K = E.A := by
    change F.A * (F.retract * E.entry).map (Int.castRingHom ℂ) = _
    rw [Matrix.map_mul, ← Matrix.mul_assoc]
    exact E.project_inclusion F h
  have hh : F.A * (K * torusOperator 0 b D z) = F.A * (torusOperator 0 c B z * K) := by
    rw [← Matrix.mul_assoc,hk,he z hz,← Matrix.mul_assoc,hf z hz,Matrix.mul_assoc,hk]
  simpa only [← Matrix.mul_assoc,F.LA,Matrix.one_mul] using congrArg (fun A => F.L * A) hh

end IntegralEmbedding

namespace Variation

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (V : Variation M r) (hf : N.RegularInCharts M f)

theorem pullback_monodromySpace_le (z : T) : (V.pullback hf).monodromySpace z ≤ V.monodromySpace (f z) := by
  let h := V.pullback_monodromyGroup_le hf z
  have hl := lieSpace_mono ((V.pullback hf).rational_algebraicMonodromy z)
    (V.rational_algebraicMonodromy (f z))
    (matrixClosure_le _ (V.rational_algebraicMonodromy (f z)) (fun e he => mem_matrixClosure _ (h he)))
  exact fun _ hv => hl hv

variable [IrreducibleSpace X] [IrreducibleSpace T] {V hf} {hs : M.Smooth} {ht : N.Smooth} {z : T} {x : X}

theorem MonodromySplit.moving_pullback_subobject (D : V.MonodromySplit hs x)
    (B : (V.pullback hf).MonodromySplit ht z) :
    (D.moving.variation.pullback hf).LocalHodgeSubobject B.moving.variation := by
  let U := B.moving.variation
  let W := D.moving.variation.pullback hf
  obtain ⟨E,he,ha,_⟩ := B.exists_original_monodromy
  obtain ⟨F,hF,hb,_⟩ := D.exists_original_monodromy
  refine ⟨rfl,fun i => ?_⟩
  have h : (E i).space ≤ (F (f i)).space := by
    rw [he,hF]
    exact V.pullback_monodromySpace_le hf i
  let K := (E i).smaller (F (f i)) h
  refine ⟨i,i,K.A,K.rational_A,K.injective,
    ((W.openPatch i i (W.covers i)).and (U.openPatch i i (U.covers i))).mono ?_⟩
  rintro y ⟨hw,hu⟩
  exact ⟨hw,hu,(E i).compatible_smaller (F (f i)) h (ha i y hu) (hb (f i) (f y) hw)⟩

end Variation
end ZilberPink.Coordinates
