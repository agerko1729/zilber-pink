import ZilberPink.AdjointTraceAction
import ZilberPink.AYMonodromy
import ZilberPink.MHConjugation
import ZilberPink.MRSpan

/-!
# Finiteness of the kernel of conjugation on the full geometric Lie algebra
-/

namespace ZilberPink.Coordinates

open Set Arithmetic
noncomputable section

variable {r s : ℕ}

theorem RationalGroup.rational_acts_kernel {G : Set (Mat r)} (hG : RationalGroup G)
    (E : IntegralEmbedding (r*r) s) : RationalGroup {A ∈ G | E.Acts A 1} := by
  constructor
  · obtain ⟨H,hH⟩ := hG.equations
    let T : Square (MvPolynomial (Fin r × Fin r) ℚ) r := fun i j => MvPolynomial.X (i,j)
    let p := fun ijk : Fin s × Fin r × Fin r => E.actsTest T 1 ijk.1 ijk.2.1 ijk.2.2
    refine ⟨H ∪ range p,Set.ext fun A => ?_⟩
    let f := MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij : Fin r × Fin r => A ij.1 ij.2)
    have ht : T.map f = A := by ext; simp [T,f]
    have he (i : Fin s) (j k : Fin r) : f (p (i,j,k)) = E.actsTest A 1 i j k := by
      change (E.actsTest T 1 i).map f j k = _
      rw [← E.actsTest_map,ht,Matrix.map_one _ f.map_zero f.map_one]
    rw [hH]
    constructor
    · rintro ⟨⟨hd,ha⟩,hb⟩
      refine ⟨hd,fun q hq => ?_⟩
      rcases hq with hq | ⟨⟨i,j,k⟩,rfl⟩
      · exact ha _ hq
      change f (p (i,j,k)) = 0
      rw [he,(E.acts_iff _ _).mp hb]
      rfl
    rintro ⟨hd,ha⟩
    refine ⟨⟨hd,fun _ h => ha _ (.inl h)⟩,(E.acts_iff _ _).mpr fun i => Matrix.ext fun j k => ?_⟩
    exact (he i j k).symm.trans (ha _ (.inr (mem_range_self (i,j,k))))
  · exact ⟨hG.one_mem,E.acts_one⟩
  · exact fun A ha B hb => ⟨hG.mul_mem A ha.1 B hb.1,by simpa only [one_mul] using ha.2.mul hb.2⟩
  intro A ha
  obtain ⟨B,hb,hab,hba⟩ := hG.inverse_mem A ha.1
  exact ⟨B,⟨hb,ha.2.inverse hab hba (one_mul _)⟩,hab,hba⟩

namespace Variation.MonodromySplit

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

theorem finite_acts_kernel : {A ∈ V.algebraicMonodromy z | D.E.Acts A 1}.Finite := by
  let K := {A ∈ V.algebraicMonodromy z | D.E.Acts A 1}
  have hG := V.rational_algebraicMonodromy z
  have hK : RationalGroup K := hG.rational_acts_kernel D.E
  have he : K ⊆ V.monodromyCentralizer z := by
    intro A hA B hB
    change B ∈ V.monodromyLie z at hB
    rw [← D.movingLie_complex] at hB
    obtain ⟨v,rfl⟩ := hB
    change D.E.asMatrix ℂ v * A = A * D.E.asMatrix ℂ v
    rw [hA.2 v,Matrix.one_mulVec]
  have hz (A : Mat r) (ha : A ∈ lie K) : A = 0 :=
    Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z hs (M.fixedPart hs)) A
      (lieSpace_mono hK hG (fun _ h => h.1) ha) (lie_subset_submodule he ha)
  have hf : (id '' K).Finite := hK.finite_image_of_exp fun _ _ A ha => by simp [hz A ha]
  simpa only [image_id] using hf

theorem finite_acts_fiber (P : Mat D.s) (hp : P.det ≠ 0) :
    {A ∈ V.algebraicMonodromy z | D.E.Acts A P}.Finite := by
  let S := {A ∈ V.algebraicMonodromy z | D.E.Acts A P}
  rcases S.eq_empty_or_nonempty with he | ⟨A,ha,hp'⟩
  · change S.Finite
    rw [he]
    exact finite_empty
  have hG := V.rational_algebraicMonodromy z
  obtain ⟨B,hb,hab,hba⟩ := hG.inverse_mem A ha
  have h := hp'.inverse hab hba (P.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hp))
  refine (D.finite_acts_kernel.image (A * ·)).subset ?_
  rintro C ⟨hc,he⟩
  refine ⟨B*C,⟨hG.mul_mem _ hb _ hc,?_⟩,by dsimp; rw [← mul_assoc,hab,one_mul]⟩
  simpa only [P.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hp)] using h.mul he

end Variation.MonodromySplit
end
end ZilberPink.Coordinates
