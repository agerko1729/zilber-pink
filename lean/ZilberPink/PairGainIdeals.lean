import ZilberPink.MLLieSemisimple
import ZilberPink.AOIdeals

/-!
# Finitely many restrictions of ideals to the derived algebra
-/

namespace ZilberPink.Coordinates.PairGain

open Set EndHodge
open scoped ComplexOrder
noncomputable section
variable {r : ℕ} {G : Set (Mat r)} (hG : RationalGroup G) {H : Mat r} (hp : H.PosDef)
    (ht : ∀ A ∈ lie G, ∃ T ∈ lie G, A.conjTranspose * H = H * T)

def Ideal (G : Set (Mat r)) (J : Submodule ℂ (Mat r)) : Prop :=
  ∀ A ∈ lie G, ∀ B ∈ J, A * B - B * A ∈ J

include hp ht in
theorem complement {J : Submodule ℂ (Mat r)} (hj : Ideal G J) :
    ∃ U : Submodule ℂ (Mat r), Ideal G U ∧ Disjoint J U ∧ ∀ X : Mat r, ∃ A ∈ J, ∃ B ∈ U, A+B=X := by
  obtain ⟨E,he⟩ := ComplexEmbedding.exists_space (subspace J)
  let K := E.perpendicular (action H)
  let U := matrixSpace K
  have hm : IsCompl (subspace J) K := by simpa only [he] using E.isCompl_perpendicular (action_posDef hp)
  refine ⟨U,?_,?_,?_⟩
  · intro A hA B hB
    obtain ⟨T,hT,hh⟩ := ht A hA
    have hk : MapsTo (ad A).mulVec K K := by
      apply E.mapsTo_perpendicular (ad_adjoint ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit) hh)
        (action_posDef hp).isHermitian
      rw [he]
      intro v hv
      change (ad T).mulVec v ∈ subspace J
      rw [← pack_unpack v,ad_mulVec_pack,mem_subspace,unpack_pack]
      exact hj T hT _ hv
    change pack (A*B-B*A) ∈ K
    rw [← ad_mulVec_pack]
    exact hk hB
  · refine Submodule.disjoint_def.mpr fun T hT hu => ?_
    have hv : pack T ∈ subspace J := by rwa [mem_subspace,unpack_pack]
    have hz := Submodule.disjoint_def.mp hm.disjoint _ hv hu
    rw [← unpack_pack T,hz]
    rfl
  intro X
  have hv : pack X ∈ subspace J ⊔ K := by rw [hm.sup_eq_top];exact Submodule.mem_top
  obtain ⟨v,hv,u,hu,he⟩ := Submodule.mem_sup.mp hv
  exact ⟨unpack v,hv,unpack u,by change pack (unpack u) ∈ K; rwa [pack_unpack],
    (congrArg unpack he).trans (unpack_pack X)⟩

def derived : LieSubalgebra ℂ (Mat r) where
  toSubmodule := derivedSpan G
  lie_mem' hx hy := bracket_mem_derivedSpan (hG.derivedSpan_le hx) (hG.derivedSpan_le hy)

include hp ht in
theorem semisimple_derived : LieAlgebra.IsSemisimple ℂ (derived hG) := by
  let L := derived hG
  have hL : Ideal G (derivedSpan G) := fun _ hx _ hy => bracket_mem_derivedSpan hx (hG.derivedSpan_le hy)
  obtain ⟨U,hU,hd,hu⟩ := complement hp ht hL
  haveI : LieAlgebra.HasTrivialRadical ℂ L := by
    apply (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ L).mpr
    intro I hI
    letI := hI
    let J := I.toSubmodule.map L.toSubmodule.subtype
    have hle : J ≤ derivedSpan G := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have hj : Ideal G J := by
      rintro X hx _ ⟨y,hy,rfl⟩
      obtain ⟨A,hA,B,hB,he⟩ := hu X
      have hb : B ∈ lie G := (eq_sub_iff_add_eq'.mpr he) ▸ (lieSpace hG).sub_mem hx (hG.derivedSpan_le hA)
      have hh : y.val * B - B * y.val = 0 :=
        Submodule.disjoint_def.mp hd _ (bracket_mem_derivedSpan (hG.derivedSpan_le y.property) hb)
          (hU _ (hG.derivedSpan_le y.property) _ hB)
      refine ⟨⁅(⟨A,hA⟩ : L),y⁆,I.lie_mem hy,?_⟩
      change A * y.val - y.val * A = X * y.val - y.val * X
      rw [← he,mul_add,add_mul,sub_eq_zero.mp hh]
      abel
    have ha : ∀ A ∈ J, ∀ B ∈ J, Commute A B := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact sub_eq_zero.mp (congrArg (fun t : I => t.val.val) (trivial_lie_zero I I ⟨a,ha⟩ ⟨b,hb⟩))
    obtain ⟨V,hV,hjv,hv⟩ := complement hp ht hj
    have hdv : derivedSpan G ≤ V := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨X,hX,Y,_,rfl⟩
      obtain ⟨A,hA,B,hB,he⟩ := hv Y
      have hc := commutes_of_abelian_ideal hp ht (hle.trans hG.derivedSpan_le) hj ha hX hA
      rw [← he,mul_add,add_mul,hc.eq,add_sub_add_left_eq_sub]
      exact hV X hX B hB
    exact bot_unique fun x hx => (LieSubmodule.mem_bot _).mpr
      (Subtype.ext (Submodule.disjoint_def.mp hjv _ ⟨x,hx,rfl⟩ (hdv x.property)))
  change LieAlgebra.IsSemisimple ℂ L
  infer_instance

include hG hp ht in
theorem finite_restrictions :
    {K | ∃ J : Submodule ℂ (Mat r), Ideal G J ∧ K = derivedSpan G ⊓ J}.Finite := by
  let L := derived hG
  letI : LieAlgebra.IsSemisimple ℂ L := semisimple_derived hG hp ht
  letI : Finite (LieIdeal ℂ L) := Arithmetic.finite_lie_ideals
  refine (finite_range (fun I : LieIdeal ℂ L => I.toSubmodule.map L.toSubmodule.subtype)).subset ?_
  rintro _ ⟨J,hJ,rfl⟩
  let I : LieIdeal ℂ L :=
    { toSubmodule := J.comap L.toSubmodule.subtype
      lie_mem := fun {x y} hy => hJ _ (hG.derivedSpan_le x.property) _ hy }
  refine ⟨I,?_⟩
  ext T
  exact ⟨fun ⟨x,hx,he⟩ => he ▸ ⟨x.property,hx⟩,fun h => ⟨⟨T,h.1⟩,h.2,rfl⟩⟩

end
end ZilberPink.Coordinates.PairGain
