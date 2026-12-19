import ZilberPink.MLLieSemisimple
import ZilberPink.ABKMonodromy
import ZilberPink.MultisectionKernel

/-!
# Normal subgroups and perfection of the monodromy Lie algebra

The adjoint metric gives an invariant complement to each
ideal. Projecting commutators onto the ideal shows that
it too is spanned by its own commutators.
-/

namespace ZilberPink.Coordinates

open EndHodge Set
open scoped ComplexOrder
noncomputable section

variable {r : ℕ}

private theorem perfect_ideal {G H : Set (Mat r)} (hG : RationalGroup G) (hH : RationalGroup H)
    (h : H ⊆ G) (hn : G ⊆ groupNormalizer H) (hd : derivedSpan G = lieSpace hG)
    {Q : Mat r} (hp : Q.PosDef) (ha : ∀ A ∈ lie G, ∃ T ∈ lie G, A.conjTranspose * Q = Q * T) :
    derivedSpan H = lieSpace hH := by
  let J := lieSpace hH
  have hle : J ≤ lieSpace hG := lieSpace_mono hH hG h
  obtain ⟨E,he⟩ := ComplexEmbedding.exists_space (subspace J)
  let K := E.perpendicular (action Q)
  let U := matrixSpace K
  have hm : IsCompl (subspace J) K := by simpa only [he] using E.isCompl_perpendicular (action_posDef hp)
  have hdis : Disjoint J U := by
    refine Submodule.disjoint_def.mpr fun T ht hu => ?_
    have hv : pack T ∈ subspace J := by rwa [mem_subspace,unpack_pack]
    have hz := Submodule.disjoint_def.mp hm.disjoint _ hv hu
    rw [← unpack_pack T,hz]
    rfl
  have hk {A B : Mat r} (hA : A ∈ lie G) (hB : B ∈ U) : A * B - B * A ∈ U := by
    obtain ⟨T,hT,hh⟩ := ha A hA
    have ht : MapsTo (ad A).mulVec K K := by
      apply E.mapsTo_perpendicular (ad_adjoint ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit) hh)
        (action_posDef hp).isHermitian
      rw [he]
      intro v hv
      change (ad T).mulVec v ∈ subspace J
      rw [← pack_unpack v,ad_mulVec_pack,mem_subspace,unpack_pack]
      exact hH.bracket_mem_of_normalizes hn hT hv
    change pack (A*B-B*A) ∈ K
    rw [← ad_mulVec_pack]
    exact ht hB
  have hdecomp (X : Mat r) : ∃ A ∈ J, ∃ B ∈ U, A+B=X := by
    have hv : pack X ∈ subspace J ⊔ K := by rw [hm.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v,hv,u,hu,he⟩ := Submodule.mem_sup.mp hv
    exact ⟨unpack v,hv,unpack u,by change pack (unpack u) ∈ K; rwa [pack_unpack],
      (congrArg unpack he).trans (unpack_pack X)⟩
  have hh : lieSpace hG ≤ derivedSpan H ⊔ U := by
    rw [← hd]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X,hX,Y,_,rfl⟩
    obtain ⟨A,hA,B,hB,h₁⟩ := hdecomp X
    obtain ⟨C,hC,D,hD,h₂⟩ := hdecomp Y
    refine Submodule.mem_sup.mpr ⟨_,bracket_mem_derivedSpan hA hC,_,
      U.sub_mem (hk hX hD) (hk (hle hC) hB),?_⟩
    rw [← h₁,← h₂]
    simp only [mul_add,add_mul]
    abel
  refine le_antisymm hH.derivedSpan_le fun T ht => ?_
  obtain ⟨A,hA,B,hB,he⟩ := Submodule.mem_sup.mp (hh (hle ht))
  have hh : B ∈ J := (eq_sub_iff_add_eq'.mpr he) ▸ J.sub_mem ht (hH.derivedSpan_le hA)
  rwa [← he,Submodule.disjoint_def.mp hdis B hh hB,add_zero]

variable {A : ModelObj} (V : Variation A.M r) (z : A.X) (K : Subgroup (A.M.Loops z)) [K.Normal]

theorem Variation.perfect_normal_monodromy :
    derivedSpan (matrixClosure (K.map (V.loopChange z))) = lieSpace (rational_matrixClosure (K.map (V.loopChange z))) := by
  let Γ := K.map (V.loopChange z)
  let H := rational_matrixClosure Γ
  let G := V.rational_algebraicMonodromy z
  have hle : Γ ≤ V.monodromyGroup z := by rw [← V.loopChange_top z]; exact Subgroup.map_mono le_top
  have hsub : matrixClosure Γ ⊆ V.algebraicMonodromy z :=
    matrixClosure_le _ G fun _ he => mem_matrixClosure _ (hle he)
  have hn : V.algebraicMonodromy z ⊆ groupNormalizer (matrixClosure Γ) := by
    apply matrixClosure_le _ H.rational_groupNormalizer
    intro e he
    rw [← V.loopChange_top z] at he
    obtain ⟨g,_,rfl⟩ := he
    apply mem_groupNormalizer_matrixClosure Γ (V.loopChange z g).det_left_ne_zero
    rintro _ ⟨t,ht,rfl⟩
    have hm : V.loopChange z (g*t*g⁻¹) ∈ Γ :=
      ⟨_,Subgroup.Normal.conj_mem (inferInstance : K.Normal) t ht g,rfl⟩
    simpa only [map_mul,_root_.map_inv,RationalChange.mul_l,RationalChange.inv_l,Matrix.inv_eq_right_inv (V.loopChange z g).lv]
      using mem_matrixClosure Γ hm
  exact perfect_ideal G H hsub hn (V.monodromy_ideal A.smooth z).2.2
    (weil_posDef (V.polarized z z (V.covers z))) (fun _ h => V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth A.smooth z) h)

end
end ZilberPink.Coordinates
