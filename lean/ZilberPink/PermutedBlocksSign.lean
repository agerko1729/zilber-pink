import ZilberPink.PermutedBlocksRational

/-!
# The signed projector attached to a simple ideal and its complement
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

/-- Action by opposite signs separates an ideal from its Killing complement. -/
def Signs (A : Mat D.s) : Prop :=
  (∀ u ∈ D.idealCoordinates J, A.mulVec u = u) ∧
  (∀ u ∈ D.idealCoordinates J.killingCompl, A.mulVec u = -u)

theorem exists_signs : ∃ A, Signs D J A := by
  let h := coordinates_compl D J
  let f := (D.idealCoordinates J).projection (D.idealCoordinates J.killingCompl) h
  let T := LinearMap.toMatrix' f
  have he (u) : T.mulVec u = f u := LinearMap.toMatrix'_mulVec _ _
  refine ⟨T+T-1,?_,?_⟩
  · intro u hu
    have ht : T.mulVec u = u := (he _).trans (Submodule.projection_apply_left h ⟨u,hu⟩)
    rw [sub_mulVec,add_mulVec,one_mulVec,ht,add_sub_cancel_right]
  intro u hu
  have ht : T.mulVec u = 0 := (he _).trans ((Submodule.projection_apply_eq_zero_iff h).mpr hu)
  rw [sub_mulVec,add_mulVec,one_mulVec,ht,zero_add,zero_sub]

theorem ext_ideal {A B : Mat D.s}
    (h : ∀ u ∈ D.idealCoordinates J, A.mulVec u = B.mulVec u)
    (k : ∀ v ∈ D.idealCoordinates J.killingCompl, A.mulVec v = B.mulVec v) : A = B := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  have hv : v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [mulVec_add,mulVec_add,h _ hx,k _ hy]

variable {D J} {A T : Mat D.s}

theorem Signs.sq (h : Signs D J A) : A * A = 1 := by
  apply ext_ideal D J
  · intro u hu
    rw [←mulVec_mulVec,h.1 _ hu,h.1 _ hu,one_mulVec]
  intro u hu
  rw [←mulVec_mulVec,h.2 _ hu,mulVec_neg,h.2 _ hu,neg_neg,one_mulVec]

theorem Signs.plus_iff (h : Signs D J A) (v : Vec D.s) :
    A.mulVec v = v ↔ v ∈ D.idealCoordinates J := by
  refine ⟨fun he => ?_,h.1 v⟩
  have hv : v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement]; trivial
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [mulVec_add,h.1 _ hx,h.2 _ hy] at he
  have hz : y = 0 := by
    funext i
    have hi := congrFun (add_left_cancel he) i
    change -y i = y i at hi
    change y i = 0
    linear_combination -hi/2
  rwa [hz,add_zero]

theorem Signs.commute_of (h : Signs D J A)
    (hj : MapsTo T.mulVec (D.idealCoordinates J) (D.idealCoordinates J))
    (hk : MapsTo T.mulVec (D.idealCoordinates J.killingCompl) (D.idealCoordinates J.killingCompl)) :
    Commute A T := by
  apply ext_ideal D J
  · intro u hu
    rw [←mulVec_mulVec,←mulVec_mulVec,h.1 _ hu,h.1 _ (hj hu)]
  intro v hv
  rw [←mulVec_mulVec,←mulVec_mulVec,h.2 _ hv,h.2 _ (hk hv),mulVec_neg]

theorem Signs.commute_bracket (h : Signs D J A) (u : Vec D.s) : Commute A (D.E.adjointMap ℂ u) := by
  have ht (K : LieIdeal ℂ (D.movingLie ℂ)) :
      MapsTo (D.E.adjointMap ℂ u).mulVec (D.idealCoordinates K) (D.idealCoordinates K) := by
    intro v hv
    change D.movingLieEquiv ℂ ((D.E.adjointMap ℂ u).mulVec v) ∈ K
    rw [D.E.adjoint_mulVec,D.movingLieEquiv_br]
    exact K.lie_mem hv
  exact h.commute_of (ht _) (ht _)

theorem Signs.commute_torus (h : Signs D J A) (hJ : IsAtom J) {i x : Space P}
    (hi : x ∈ D.moving.variation.patch i) {t : ℂ} (ht : t ≠ 0) :
    Commute A (torusOperator 0 D.moving.label (D.moving.H i x) t) :=
  h.commute_of (preserves_ideal D J hJ hi ht) (preserves_complement D J hJ hi ht)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
