import ZilberPink.PermutedBlocksRational
import ZilberPink.MQSubquotient
import ZilberPink.AVPolarization

/-!
# Rational quotients with prescribed section and kernel
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

theorem exists_section (U N : Submodule ℂ (Vec r)) (hc : IsCompl U N)
    (hr : Defined U) (hn : Defined N) (hd : finrank ℂ U = 3) :
    ∃ (E : IntegralEmbedding r 3) (T : MTQuotient r 3), E.space = U ∧ T.sectionMap = E.A ∧
      ∀ u ∈ N, T.q.mulVec u = 0 := by
  obtain ⟨m,i,l,hl,he⟩ := exists_integral_embedding U hr
  have hm : m = 3 := by
    let E : IntegralEmbedding r m := ⟨i,l,hl⟩
    change E.space = U at he
    rwa [←he,IntegralEmbedding.space,LinearMap.finrank_range_of_inj E.injective,finrank_pi,Fintype.card_fin] at hd
  subst m
  let E : IntegralEmbedding r 3 := ⟨i,l,hl⟩
  change E.space = U at he
  let f := U.projection N hc
  let X := LinearMap.toMatrix' f
  have hx (v : Vec r) : X.mulVec v = f v := LinearMap.toMatrix'_mulVec _ _
  have h₁ (v : Vec r) (hv : v ∈ U) : X.mulVec v = v :=
    (hx v).trans (Submodule.projection_apply_left hc ⟨v,hv⟩)
  have h₂ (v : Vec r) (hv : v ∈ N) : X.mulVec v = 0 :=
    (hx v).trans ((Submodule.projection_apply_eq_zero_iff hc).mpr hv)
  have hX (σ : ℂ ≃+* ℂ) : X.map σ = X := by
    have h (v : Vec r) : (X.map σ).mulVec v = σ ∘ X.mulVec (σ.symm ∘ v) := by
      have h' := funext (σ.toRingHom.map_mulVec X (σ.symm ∘ v))
      change σ ∘ X.mulVec (σ.symm ∘ v) = (X.map σ).mulVec (σ ∘ (σ.symm ∘ v)) at h'
      rw [show σ ∘ (σ.symm ∘ v) = v from funext fun j => σ.apply_symm_apply _] at h'
      exact h'.symm
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    have hv : v ∈ U ⊔ N := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
    rw [mulVec_add,mulVec_add,h u,h w,h₁ _ (hr σ.symm _ hu),h₂ _ (hn σ.symm _ hw),h₁ _ hu,h₂ _ hw]
    ext; simp
  have hq (σ : ℂ ≃+* ℂ) : (E.L * X).map σ = E.L * X := by
    have hL : E.L.map σ = E.L := by ext; simp [IntegralEmbedding.L]
    rw [Matrix.map_mul,hL,hX]
  have ha : X * E.A = E.A := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [←mulVec_mulVec,h₁ _ (he ▸ E.mem_space v)]
  refine ⟨E,⟨E.L*X,E.A,by rw [Matrix.mul_assoc,ha,E.LA],hq,E.rational_A⟩,he,rfl,?_⟩
  intro u hu
  change (E.L * X).mulVec u = _
  rw [←mulVec_mulVec,h₂ _ hu,mulVec_zero]

structure Supported (L : Block D.s) : Prop where
  image : L.image = D.idealCoordinates J
  kills : ∀ v ∈ D.idealCoordinates J.killingCompl, L.proj.q.mulVec v = 0
  form : ∀ i u v, pairing L.Q u v =
    pairing (D.moving.variation.Q i) (L.proj.sectionMap.mulVec u) (L.proj.sectionMap.mulVec v)

theorem exists_supported_of_finrank (hd : finrank ℂ (D.idealCoordinates J) = 3)
    (hr : Defined (D.idealCoordinates J)) :
    ∃ L : Block D.s, Supported D J L := by
  obtain ⟨E,T,he,ht,hk⟩ := exists_section _ _ (coordinates_compl D J) hr (compl_defined D J hr) hd
  let L : Block D.s := ⟨T,E.form (D.moving.variation.Q z)⟩
  refine ⟨L,?_,hk,fun i u v => ?_⟩
  · change T.sectionMap.mulVecLin.range = _
    rw [ht]
    exact he
  change pairing (E.form (D.moving.variation.Q z)) u v =
    pairing (D.moving.variation.Q z) (T.sectionMap.mulVec u) (T.sectionMap.mulVec v)
  rw [ht,E.pairing_form]

theorem exists_supported (hs : D.s = 6) (hJ : IsAtom J) (hr : Defined (D.idealCoordinates J)) :
    ∃ L : Block D.s, Supported D J L :=
  exists_supported_of_finrank D J (atom_three D J (by omega) hJ) hr

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
