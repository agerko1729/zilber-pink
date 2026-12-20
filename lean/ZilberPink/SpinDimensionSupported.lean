import ZilberPink.SpinDimensionIdeals

/-! Orthogonal rational projections onto the ternary summands add up to the identity. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
  (D : V.MonodromySplit A.smooth z) (J : LieIdeal ℂ (D.movingLie ℂ))
open Permuted (Block Defined exists_section)

theorem coordinates_compl :
    IsCompl (D.idealCoordinates J) (D.idealCoordinates J.killingCompl) := by
  haveI := D.isKilling_movingLie ℂ
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff.mpr (ideal_sup_complement D J)⟩
  intro v hv
  have hh : D.movingLieEquiv ℂ v ∈ J ⊓ J.killingCompl := hv
  rw [J.isCompl_killingCompl.inf_eq_bot,LieSubmodule.mem_bot] at hh
  exact (Submodule.mem_bot ℂ).mpr ((D.movingLieEquiv ℂ).injective (hh.trans (map_zero _).symm))

theorem killing_aut (σ : ℂ ≃+* ℂ) (u v : Vec D.s) :
    D.E.killing ℂ (σ ∘ u) (σ ∘ v) = σ (D.E.killing ℂ u v) := by
  have he (w : Vec D.s) : D.E.adjointMap ℂ (σ ∘ w) = (D.E.adjointMap ℂ w).map σ := by
    let T := D.E.structureMatrix.map (Int.castRingHom ℂ)
    have ht : T.map σ.toRingHom = T := by ext; simp [T]
    have hm : T.mulVec (σ ∘ w) = σ ∘ T.mulVec w := by
      funext k
      change _ = σ.toRingHom (T.mulVec w k)
      rw [σ.toRingHom.map_mulVec,ht]
      rfl
    change EndHodge.unpack (T.mulVec (σ ∘ w)) = _
    rw [hm]
    rfl
  rw [IntegralEmbedding.killing_apply,IntegralEmbedding.killing_apply,he,he,←Matrix.map_mul]
  simp only [Matrix.trace,diag_apply,map_apply,map_sum]

theorem compl_defined (hj : Defined (D.idealCoordinates J)) :
    Defined (D.idealCoordinates J.killingCompl) := by
  intro σ v hv
  apply J.mem_killingCompl.mpr
  intro w hw
  obtain ⟨u,rfl⟩ := (D.movingLieEquiv ℂ).surjective w
  have hu := hj σ.symm u hw
  have he : σ ∘ (σ.symm ∘ u) = u := funext fun k => σ.apply_symm_apply _
  change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ u) (D.movingLieEquiv ℂ (σ ∘ v)) = 0
  rw [← D.killing_eq,←he,killing_aut,D.killing_eq]
  exact (congrArg σ (J.mem_killingCompl.mp hv _ hu)).trans (map_zero σ)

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

theorem Supported.fixes {D : V.MonodromySplit A.smooth z} {J : LieIdeal ℂ (D.movingLie ℂ)}
    {L : Block D.s} (h : Supported D J L) {u : Vec D.s} (hu : u ∈ D.idealCoordinates J) :
    L.proj.sectionMap.mulVec (L.proj.q.mulVec u) = u := by
  rw [←h.image] at hu
  obtain ⟨w,rfl⟩ := hu
  change L.proj.sectionMap.mulVec (L.proj.q.mulVec (L.proj.sectionMap.mulVec w)) = _
  rw [mulVec_mulVec _ L.proj.q,L.proj.right_inv,one_mulVec]
  rfl

theorem TernaryIdeals.projections {D : V.MonodromySplit A.smooth z} (h : TernaryIdeals D) :
    ∃ (n : ℕ) (L : Fin n → Block D.s), (∀ i, ∃ J, IsAtom J ∧ Supported D J (L i)) ∧
      ∑ i, (L i).proj.sectionMap * (L i).proj.q = 1 := by
  obtain ⟨n,J,hJ,ht,ho⟩ := FrickeIdeal.ideal_decomposition D
  have hd (j) := (h _ (hJ j)).1
  choose L hL using fun j => exists_supported_of_finrank D (J j) (hd j) (h _ (hJ j)).2
  have hz (j k : Fin n) (hjk : j ≠ k) (u : Vec D.s) (hu : u ∈ D.idealCoordinates (J k)) :
      (L j).proj.q.mulVec u = 0 := by
    apply (hL j).kills
    apply (J j).mem_killingCompl.mpr
    intro v hv
    obtain ⟨w,rfl⟩ := (D.movingLieEquiv ℂ).surjective v
    change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ w) (D.movingLieEquiv ℂ u) = 0
    rw [← D.killing_eq]
    exact ho j k hjk w hv u hu
  let T := ∑ j, (L j).proj.sectionMap * (L j).proj.q
  have hv (k : Fin n) (v : Vec D.s) (hv : v ∈ D.idealCoordinates (J k)) : T.mulVec v = v := by
    rw [show T = ∑ j, (L j).proj.sectionMap * (L j).proj.q from rfl,sum_mulVec,Finset.sum_eq_single k]
    · rw [←mulVec_mulVec,(hL k).fixes hv]
    · intro j _ hj
      rw [←mulVec_mulVec,hz j k hj v hv,mulVec_zero]
    simp
  have he : T = 1 := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    rw [one_mulVec]
    exact Submodule.iSup_induction (motive:=fun v => T.mulVec v = v) (fun j => D.idealCoordinates (J j))
      (show v ∈ ⨆ j, D.idealCoordinates (J j) by rw [ht];trivial) hv T.mulVec_zero
      (fun x y hx hy => by dsimp only at hx hy ⊢; rw [mulVec_add,hx,hy])
  exact ⟨n,L,fun j => ⟨J j,hJ j,hL j⟩,he⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
