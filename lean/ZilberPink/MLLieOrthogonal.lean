import ZilberPink.MLOrthogonal
import ZilberPink.EARecover
import ZilberPink.AVAdjoint

/-!
# Abelian ideals in matrix Lie algebras

If adjoints stay in the Lie algebra, the induced Weil
metric on endomorphisms gives each ideal an invariant
orthogonal complement. Any abelian ideal is central.
-/

namespace ZilberPink.Coordinates.EndHodge

open Matrix Set
open scoped ComplexOrder

variable {r : ℕ} {A H T : Mat r}

theorem pair_conjTranspose (B C : Mat r) :
    (pair B C).conjTranspose = pair B.conjTranspose C.conjTranspose := by
  ext i j
  exact map_mul (starRingEnd ℂ) _ _

theorem ad_adjoint (hu : IsUnit H.det) (h : A.conjTranspose * H = H * T) :
    (ad A).conjTranspose * action H = action H * ad T := by
  have he : H⁻¹ * A.conjTranspose = T * H⁻¹ := by
    calc
      _ = H⁻¹ * (A.conjTranspose * H) * H⁻¹ := by simp only [mul_assoc, H.mul_nonsing_inv hu, mul_one]
      _ = _ := by rw [h, H.nonsing_inv_mul_cancel_left _ hu]
  simp only [ad, action, conjTranspose_sub, pair_conjTranspose, conjTranspose_one, sub_mul, mul_sub,
    pair_mul, mul_one, one_mul, h, he]

variable {L J : Submodule ℂ (Mat r)}

theorem commutes_of_abelian_ideal (hp : H.PosDef)
    (ht : ∀ A ∈ L, ∃ T ∈ L, A.conjTranspose * H = H * T) (hle : J ≤ L)
    (hj : ∀ A ∈ L, ∀ B ∈ J, A * B - B * A ∈ J) (ha : ∀ A ∈ J, ∀ B ∈ J, Commute A B)
    {X Y : Mat r} (hx : X ∈ L) (hy : Y ∈ J) : Commute X Y := by
  obtain ⟨E, he⟩ := ComplexEmbedding.exists_space (subspace J)
  let K := E.perpendicular (action H)
  have hm : IsCompl (subspace J) K := by simpa only [he] using E.isCompl_perpendicular (action_posDef hp)
  have hk : MapsTo (ad Y).mulVec K K := by
    obtain ⟨T, hT, hh⟩ := ht _ (hle hy)
    apply E.mapsTo_perpendicular (ad_adjoint ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit) hh)
      (action_posDef hp).isHermitian
    rw [he]
    intro v hv
    change (ad T).mulVec v ∈ subspace J
    rw [← pack_unpack v, ad_mulVec_pack, mem_subspace, unpack_pack]
    exact hj _ hT _ hv
  have hab : ∀ v ∈ subspace J, (ad Y).mulVec v = 0 := by
    intro v hv
    rw [← pack_unpack v, ad_mulVec_pack, (ha _ hy (unpack v) hv).eq, sub_self]
    rfl
  have h₁ : (ad Y).mulVec (pack X) ∈ K := by
    have he : pack X ∈ subspace J ⊔ K := by rw [hm.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨v, hv, u, hu, he⟩ := Submodule.mem_sup.mp he
    rw [← he, mulVec_add, hab v hv, zero_add]
    exact hk hu
  have h₂ : (ad Y).mulVec (pack X) ∈ subspace J := by
    rw [ad_mulVec_pack, mem_subspace, unpack_pack, ← neg_sub]
    exact J.neg_mem (hj _ hx _ hy)
  have he := Submodule.disjoint_def.mp hm.disjoint _ h₂ h₁
  rw [ad_mulVec_pack] at he
  have hh : Y * X - X * Y = 0 := by
    rw [← unpack_pack (Y * X - X * Y), he]
    rfl
  exact (sub_eq_zero.mp hh).symm

end ZilberPink.Coordinates.EndHodge
