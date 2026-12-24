import ZilberPink.FilteredLie.Actions
import ZilberPink.FilteredLie.Gluing
import ZilberPink.FilteredLie.Matches

/-!
# Betti comparison for moving adjoints with rational ternary ideals
-/

/-!
## Transport of simple summands of the moving adjoint

The structure constants of the bracket are integral. Consequently
the linear part of the semilinear comparison preserves the bracket.
It carries each simple summand and its Killing complement to a
corresponding pair. The simple summand need not be fixed.
-/

namespace ZilberPink.Coordinates.Descent

open Fuchsian.SpinSquare Dimension Matrix Set Function AffinePrincipal
open private pullIdeals from ZilberPink.SpinDimensionEquiv
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

variable {A : ModelObj} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {E : Mat D.s}

theorem image_simple (hJ : IsAtom J) (he : E ∈ D.E.bracketGroup) :
    ∃ K : LieIdeal ℂ (D.movingLie ℂ), IsAtom K ∧
      MapsTo E.mulVec (D.idealCoordinates J) (D.idealCoordinates K) := by
  let e := D.movingLieEquiv ℂ
  have hu := (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr he.1)
  let G := LinearEquiv.ofBijective E.mulVecLin
    ⟨mulVec_injective_iff_isUnit.mpr hu, mulVec_surjective_iff_isUnit.mpr hu⟩
  let f := e.symm.trans (G.trans e)
  have h (v) : f (e v) = e (E.mulVec v) := by
    change e (E.mulVec (e.symm (e v))) = _
    rw [e.symm_apply_apply]
  have hb (v w) : f ⁅v,w⁆ = ⁅f v,f w⁆ := by
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    have hc (u v) : ⁅e u, e v⁆ = e (D.E.br ℂ u v) := (D.movingLieEquiv_br ℂ u v).symm
    rw [hc, h, h, h, hc, he.2]
  let H : D.movingLie ℂ →ₗ⁅ℂ⁆ D.movingLie ℂ := { toLinearMap := f.toLinearMap, map_lie' := hb _ _ }
  let F := LieEquiv.ofBijective H f.bijective
  refine ⟨pullIdeals F.symm J, ((pullIdeals F.symm).isAtom_iff J).mpr hJ, fun v hv => ?_⟩
  change F.symm (e (E.mulVec v)) ∈ J
  rw [← show F (e v) = _ from h v, F.symm_apply_apply]
  exact hv

/-- A rational quotient with the given ideal as section and the Killing
complement as kernel. -/
structure IdealQuotient (J : LieIdeal ℂ (D.movingLie ℂ)) (P : MTQuotient D.s 3) : Prop where
  image : P.sectionMap.mulVecLin.range = D.idealCoordinates J
  kills : ∀ v ∈ D.idealCoordinates J.killingCompl, P.q.mulVec v = 0

namespace IdealQuotient

variable {D} {P Q : MTQuotient D.s 3} (h : IdealQuotient D J P)
include h

theorem fixes {v : Vec D.s} (hv : v ∈ D.idealCoordinates J) :
    P.sectionMap.mulVec (P.q.mulVec v) = v := by
  rw [← h.image] at hv
  obtain ⟨w, rfl⟩ := hv
  change P.sectionMap.mulVec (P.q.mulVec (P.sectionMap.mulVec w)) = _
  rw [mulVec_mulVec w, P.right_inv, one_mulVec]
  rfl

theorem projector_eq (h' : IdealQuotient D J Q) : P.sectionMap * P.q = Q.sectionMap * Q.q := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  have hv : v ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement]; trivial
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  simp only [← mulVec_mulVec, mulVec_add, h.kills _ hw, h'.kills _ hw, mulVec_zero, add_zero, h.fixes hu, h'.fixes hu]

/-- Compatibility on sections implies compatibility on quotients. -/
theorem intertwines (h' : IdealQuotient D K Q) (he : E ∈ D.E.bracketGroup)
    {B : Mat 3} (hb : E * P.sectionMap = Q.sectionMap * B) :
    B.det ≠ 0 ∧ Q.q * E = B * P.q := by
  have hf (v) : E.mulVec (P.sectionMap.mulVec v) = Q.sectionMap.mulVec (B.mulVec v) := by
    rw [mulVec_mulVec, mulVec_mulVec, hb]
  have hi : Injective B.mulVec := by
    intro v w hv
    have hx := (hf v).trans ((congrArg Q.sectionMap.mulVec hv).trans (hf w).symm)
    have hu := (Matrix.isUnit_iff_isUnit_det E).mpr (isUnit_iff_ne_zero.mpr he.1)
    have hy := mulVec_injective_iff_isUnit.mpr hu hx
    simpa only [mulVec_mulVec, P.right_inv, one_mulVec] using congrArg P.q.mulVec hy
  have hB := mulVec_injective_iff_isUnit.mp hi
  have hc : MapsTo E.mulVec (D.idealCoordinates J.killingCompl) (D.idealCoordinates K.killingCompl) := by
    intro u hu
    apply K.mem_killingCompl.mpr
    intro w hw
    obtain ⟨v, rfl⟩ := (D.movingLieEquiv ℂ).surjective w
    have hv : v ∈ Q.sectionMap.mulVecLin.range := h'.image.symm ▸ hw
    obtain ⟨t, rfl⟩ := hv
    obtain ⟨t, rfl⟩ := mulVec_surjective_iff_isUnit.mpr hB t
    change killingForm ℂ (D.movingLie ℂ) (D.movingLieEquiv ℂ (Q.sectionMap.mulVec (B.mulVec t)))
      (D.movingLieEquiv ℂ (E.mulVec u)) = 0
    rw [← hf, ← D.killing_eq, GroupRigidity.killing_invariant D he, D.killing_eq]
    have ht : P.sectionMap.mulVec t ∈ D.idealCoordinates J := by rw [← h.image]; exact ⟨t, rfl⟩
    exact J.mem_killingCompl.mp hu _ ht
  refine ⟨((Matrix.isUnit_iff_isUnit_det B).mp hB).ne_zero, Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have hv : v ∈ P.sectionMap.mulVecLin.range ⊔ D.idealCoordinates J.killingCompl := by
    rw [h.image, ideal_sup_complement]; trivial
  obtain ⟨_, ⟨t, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  change (Q.q * E).mulVec (P.sectionMap.mulVec t + w) = (B * P.q).mulVec (P.sectionMap.mulVec t + w)
  simp only [← mulVec_mulVec, mulVec_add, h.kills _ hw, h'.kills _ (hc hw), mulVec_zero, add_zero, hf]
  rw [mulVec_mulVec _ Q.q, Q.right_inv, one_mulVec, mulVec_mulVec _ P.q, P.right_inv, one_mulVec]

theorem comparison (h' : IdealQuotient D K Q) (he : E ∈ D.E.bracketGroup)
    (hm : MapsTo E.mulVec (D.idealCoordinates J) (D.idealCoordinates K)) :
    ∃ S : Mat 3, S.det ≠ 0 ∧ Q.q * E = S⁻¹ * P.q := by
  let B := Q.q * E * P.sectionMap
  have hb : E * P.sectionMap = Q.sectionMap * B := by
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    have hv : P.sectionMap.mulVec v ∈ D.idealCoordinates J := by rw [← h.image]; exact ⟨v, rfl⟩
    simp only [B, ← mulVec_mulVec, h'.fixes (hm hv)]
  obtain ⟨hd, hq⟩ := h.intertwines h' he hb
  have hu := isUnit_iff_ne_zero.mpr hd
  exact ⟨B⁻¹, (B.isUnit_nonsing_inv_det hu).ne_zero, by rwa [nonsing_inv_nonsing_inv _ hu]⟩

end IdealQuotient
end
end ZilberPink.Coordinates.Descent

/-!
## The commutant on a simple summand

An eigenspace of a commuting endomorphism gives a Lie ideal.
-/

namespace ZilberPink.Coordinates.Descent.IdealQuotient
open Matrix
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    {D : V.MonodromySplit A.smooth z} {J : LieIdeal ℂ (D.movingLie ℂ)} {P : MTQuotient D.s 3}

theorem scalar (h : IdealQuotient D J P) (hJ : IsAtom J) (M : Mat 3)
    (hm : ∀ v : Vec D.s, Commute M (P.l (D.E.adjointMap ℂ v))) :
    ∃ c : ℂ, M = c • (1 : Mat 3) := by
  let e := D.movingLieEquiv ℂ
  let A := D.E.adjointMap ℂ
  let f := e.toLinearMap.comp P.sectionMap.mulVecLin
  have hf v : f v ∈ J := by
    change P.sectionMap.mulVec v ∈ D.idealCoordinates J
    rw [← h.image]; exact ⟨v,rfl⟩
  have hq v : P.q.mulVec (e.symm (f v)) = v := by
    rw [show f v = e (P.sectionMap.mulVec v) from rfl,e.symm_apply_apply,mulVec_mulVec,P.right_inv,one_mulVec]
  have hb u v : ⁅e u, f v⁆ = f ((P.l (A u)).mulVec v) := by
    have he : ⁅e u, f v⁆ = e ((A u).mulVec (P.sectionMap.mulVec v)) := by
      rw [D.E.adjoint_mulVec,D.movingLieEquiv_br]; rfl
    have ht : (A u).mulVec (P.sectionMap.mulVec v) ∈ D.idealCoordinates J := by
      change e _ ∈ J
      rw [←he]
      exact J.lie_mem (hf v)
    rw [he,P.l_apply,←mulVec_mulVec,←mulVec_mulVec]
    exact congrArg e (h.fixes ht).symm
  let L : Module.End ℂ (Vec 3) := M.mulVecLin
  obtain ⟨c,hc⟩ := L.exists_eigenvalue
  obtain ⟨u,hu,hu'⟩ := hc.exists_hasEigenvector
  let K : LieIdeal ℂ (D.movingLie ℂ) :=
    { toSubmodule := (L.eigenspace c).map f
      lie_mem := by
        rintro a _ ⟨v,hv,rfl⟩
        obtain ⟨b,rfl⟩ := e.surjective a
        refine ⟨_,?_,(hb b v).symm⟩
        change v ∈ L.eigenspace c at hv
        change (P.l (A b)).mulVec v ∈ L.eigenspace c
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        change M.mulVec v = c • v at hv
        change M.mulVec ((P.l (A b)).mulVec v) = _
        rw [mulVec_mulVec,(hm b).eq,←mulVec_mulVec,hv,mulVec_smul] }
  have hK : K = J := by
    have hl : K ≤ J := by rintro a ⟨v,_,rfl⟩; exact hf v
    by_contra hh
    have hk : f u ∈ K := ⟨u,hu,rfl⟩
    rw [hJ.2 _ (lt_of_le_of_ne hl hh),LieSubmodule.mem_bot] at hk
    exact hu' (by rw [←hq u,hk,map_zero,mulVec_zero])
  refine ⟨c,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have hv : f v ∈ K := hK.symm ▸ hf v
  obtain ⟨w,hw,he⟩ := hv
  have hEq : w = v := by rw [←hq w,he,hq]
  change w ∈ L.eigenspace c at hw
  rw [hEq,Module.End.mem_eigenspace_iff] at hw
  rw [smul_mulVec,one_mulVec]
  exact hw

end
end ZilberPink.Coordinates.Descent.IdealQuotient

/-!
## Local simple summands on a shared encoding arc

The same arc tests flat filtration endomorphisms and retains the
whole monodromy Lie algebra. Thus each local ternary factor moves
on the arc, even if it is permuted by loops.
-/

namespace ZilberPink.Coordinates.Descent

open Matrix Filter FlagJets FlagJets.Recenter AffinePrincipal PlaneVariation
  Fuchsian Fuchsian.SpinSquare Dimension
open private ad_parabolic_of_step_zero from ZilberPink.SpinDimensionVisible
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}
  {z : (obj p hp).X} (D : V.MonodromySplit (obj p hp).smooth z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

private def Detects (N : ℕ) : Prop :=
  Determines (U).label p.totalDegree N ∧ ∀ x : part p,
    lieSpace (((U).pullback (regular_arcMap x N)).rational_algebraicMonodromy
      (AffineLine.of 0 (zero_notMem_punctures x N))) = lieSpace ((U).rational_algebraicMonodromy x)

private theorem detects_order : ∃ N, Detects D N := by
  let s := D.s + D.s
  obtain ⟨N, _, hn⟩ := uniform_order (D.s + s*s) p.totalDegree
  refine ⟨N, hn _ (Nat.le_add_right ..) _ _ le_rfl, fun x => ?_⟩
  let o := AffineLine.of 0 (zero_notMem_punctures x N)
  have h := (U).monodromy_eq_of_frozenPair (A := LineProduct.base (punctures x N))
    (B := obj p hp) (regular_arcMap x N) o
  rw [show arcMap x N o = x from arcMap_zero x N _] at h
  exact h (genericGroup_arc ((U).frozenPair x) x (hn (s*s) (Nat.le_add_left ..) _ _ le_rfl))

variable {N : ℕ} {x : part p}

private theorem fixed_step_arc (hi : D.flatIdeal = ⊥) (hn : Detects D N) {v : Vec D.s}
    (hv : ∀ᶠ t in 𝓝 0, v ∈ step (U).label ((U).H x (shift x (arc d N t))) 0) : v = 0 := by
  have hm : (U).FlatFlagGerm x x (J v) := by
    apply (hn.1.preserves_iff_arc _).mpr
    filter_upwards [hv, (arc_tendsto d N).eventually
      ((near_iff_shift x _).mp ((U).openPatch x x ((U).covers x)))] with t ht hx
    exact ad_parabolic_of_step_zero (A := obj p hp) D hx ht
  letI := (obj p hp).M.pathConnected_points
  let γ := PathConnectedSpace.somePath ((obj p hp).M.point x) ((obj p hp).M.point z)
  let T := (U).transportChange γ
  have hT : T.l ∈ D.E.bracketGroup := ⟨T.det_left_ne_zero, D.transport_preserves_bracket γ⟩
  have hu : T.l.mulVec v ∈ D.invisible := by
    apply (D.mem_flatIdeal_iff _).mpr
    rw [GroupRigidity.adjoint_conjugate D.E hT, inv_eq_right_inv T.lv]
    exact ((U).flatFlagGerm_along (obj p hp).smooth γ _).mp hm
  rw [D.invisible_eq_bot_iff.mpr hi, Submodule.mem_bot] at hu
  exact T.flatEquiv.injective (hu.trans (mulVec_zero T.l).symm)

private theorem block_ray (hi : D.flatIdeal = ⊥) (hn : Detects D N) {L : Permuted.Block D.s}
    {K : LieIdeal ℂ (D.movingLie ℂ)} (hK : IsAtom K) (hL : IdealQuotient (A := obj p hp) D K L.proj)
    {a : Fin 3 → ℤ} {H : part p → Mat 3} (hs : Shape a)
    (hf : (model p).Near x (AtFrame (A := obj p hp) D L x a H))
    {F : ℂ → Mat D.s} (hF : ∀ᶠ t in 𝓝 0, step (U).label (F t) 1 =
      step (U).label ((U).H x (shift x (arc d N t))) 1)
    {i : Fin D.s} (hj : 1 ≤ (U).label i) (ha : AnalyticAt ℂ (fun t => L.proj.q.mulVec ((F t).col i)) 0)
    (h₀ : L.proj.q.mulVec ((F 0).col i) ≠ 0) :
    ∃ X : BlockRay D.s, X.proj = L.proj ∧ X.frame.label = a ∧ X.frame.H = H x ∧
      X.u = fun t => L.proj.q.mulVec ((F t).col i) := by
  let g := fun t => shift x (arc d N t)
  let u := fun t => L.proj.q.mulVec ((F t).col i)
  have hg : g 0 = x := by simp [g]
  have hh : ∀ᶠ t in 𝓝 0, AtFrame (A := obj p hp) D L x a H (g t) ∧ u t ∈ piece a (H (g t)) 1 := by
    filter_upwards [hF, (arc_tendsto d N).eventually ((near_iff_shift x _).mp hf)] with t ht hq
    obtain ⟨v, hv, he⟩ := hq.2.2.1.maps_step (D.moving.basis _ _ hq.1) hq.2.1.basis 1
      (ht.subset (piece_le_step hj (column_in_piece (U).label (F t) i)))
    exact ⟨hq, v, fun j h => hv j (fun h' => h (le_antisymm (hs.hi j) h')), he⟩
  have hm : MovingConic a L.Q (H x) u := by
    refine ⟨ha, h₀, by simpa only [hg] using hh.self_of_nhds.2, ?_, ?_⟩
    · exact hh.mono fun t ht => ht.1.2.1.orthogonal 1 1 _ _ ht.2 ht.2 (by omega)
    intro he
    have hz : L.proj.sectionMap.mulVec (u 0) = 0 := by
      apply fixed_step_arc D hi hn (x := x)
      filter_upwards [hh, he] with t ht he
      obtain ⟨c, he⟩ := he
      rw [he]
      exact ht.1.2.2.2.maps_step ht.1.2.1.basis (D.moving.basis _ _ ht.1.1) 0
        (piece_le_step (by omega : (0 : ℤ) ≤ 1) (FiniteMonodromy.columns_smul ht.2 c))
    exact h₀ (L.section_injective (hz.trans (mulVec_zero _).symm))
  let W := (U).pullback (regular_arcMap x N)
  let o := AffineLine.of 0 (zero_notMem_punctures x N)
  let X : BlockRay D.s := {
    P := punctures x N, x := o, center := rfl, V := W, weight := rfl,
    proj := L.proj, frame := ⟨a, L.Q, H x, hf.self.2.1, hs⟩,
    H := H ∘ g, initial := congrArg H hg, u := u, conic := hm
    marked := by
      have hd := (punctures x N).finite_toSet.isClosed.isOpen_compl.eventually_mem (zero_notMem_punctures x N)
      filter_upwards [hh, hd] with t ht hd
      let w := line (punctures x N) t
      have hw : arcMap x N w = g t := by rw [arcMap, show AffineLine.coord w = t from coord_line hd]
      have ho : arcMap x N o = x := arcMap_zero _ _ _
      change arcMap x N w ∈ (U).patch (arcMap x N o) ∧ Polarized 0 a L.Q (H (g t)) ∧
        WeightZeroMap L.proj.q (U).label ((U).H (arcMap x N o) (arcMap x N w)) a (H (g t)) ∧
        WeightZeroMap L.proj.sectionMap a (H (g t)) (U).label ((U).H (arcMap x N o) (arcMap x N w)) ∧ _
      rw [hw, ho]
      exact ⟨ht.1.1, ht.1.2.1, ht.1.2.2.1, ht.1.2.2.2, ht.2⟩
    scalar := by
      intro M hM
      rw [hn.2 x] at hM
      exact hL.scalar hK M fun v => hM _ (HodgeMinors.adjoint_at D x v) }
  exact ⟨X, rfl, rfl, rfl, rfl⟩

end
end ZilberPink.Coordinates.Descent

/-!
## Comparing the local ternary factors of a visible adjoint

Transport sends simple ideals to simple ideals. Each source quotient
and its corresponding target quotient yield period lines with
conjugate Taylor coefficients. No individual ideal needs to be
invariant under monodromy.
-/

namespace ZilberPink.Coordinates.Descent

open Matrix Filter FlagJets FlagJets.Recenter AffinePrincipal PlaneVariation
  Fuchsian Fuchsian.SpinSquare Dimension FrameConjugate
open private Link Link.mul link_fixed related_sum from ZilberPink.FilteredLie.Presentation
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

/-- A split quotient onto a nonzero F¹ cannot annihilate
all the filtered columns of an adapted frame. -/
private theorem projected_column {P : MTQuotient r 3} {a : Fin r → ℤ} {b : Fin 3 → ℤ}
    {A B : Mat r} {C : Mat 3} (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hP : WeightZeroMap P.sectionMap b C a B) (hF : step a A 1 = step a B 1)
    {k : Fin 3} (hk : b k = 1) : ∃ i, 1 ≤ a i ∧ P.q.mulVec (A.col i) ≠ 0 := by
  by_contra! h
  have hz (v : Vec r) (hv : v ∈ step a B 1) : P.q.mulVec v = 0 := by
    rw [← hF] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [mulVec_mulVec]
    ext j
    change ∑ i, (P.q * A) j i * u i = 0
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : 1 ≤ a i
    · exact mul_eq_zero_of_left (congrFun (h i hi) j) _
    exact mul_eq_zero_of_right _ (hu i hi)
  have hc := hz _ (hP.maps_step hC hB 1 (piece_le_step hk.ge (column_in_piece b C k)))
  rw [mulVec_mulVec, P.right_inv, one_mulVec] at hc
  exact hC (det_eq_zero_of_column_eq_zero k (fun i => congrFun hc i))

variable {V : Variation (obj p hp).M r} {J : Operation r} {x y : part p} {σ : ℂ ≃+* ℂ}

private theorem linked_columns {E : Mat r} (he : E.det ≠ 0)
    (h : Generic.Matches V x V y σ E) (N : ℕ)
    {P P' : MTQuotient r 3} {S : Mat 3} (hs : S.det ≠ 0) (hq : P'.q * E = S⁻¹ * P.q)
    {b : Fin 3 → ℤ} {H : Mat 3} (hH : H.det ≠ 0) (hk : ∃ k, b k = 1)
    (hP : WeightZeroMap P.sectionMap b H V.label (V.H x x)) :
    ∃ (F G : ℂ → Mat r) (j : Fin r), 1 ≤ V.label j ∧
      (∀ᶠ t in 𝓝 0, step V.label (F t) 1 = step V.label (V.H x (shift x (arc d N t))) 1) ∧
      (∀ᶠ t in 𝓝 0, step V.label (G t) 1 = step V.label (V.H y (shift y (arc d N t))) 1) ∧
      let u := fun t => P.q.mulVec ((F t).col j)
      let v := fun t => P'.q.mulVec ((G t).col j)
      AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ AnalyticAt ℂ v 0 ∧ v 0 ≠ 0 ∧
        LineJets σ u (fun t => S.mulVec (v t)) := by
  let B := V.H x x
  obtain ⟨M,hM⟩ := exists_normalized V x (V.polarized x x (V.covers x)).basis (fun _ => rfl)
  obtain ⟨M',hM',hm⟩ := h B M hM
  let a := arc d N
  let F := fun t => B * M (a t)
  let G := fun t => (E * B.map σ) * M' (a t)
  have ha : AnalyticAt ℂ a 0 := arc_analytic d N 0
  have ht : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [a,arc_zero] using ha.continuousAt.tendsto
  have hFx : ∀ᶠ t in 𝓝 0, step V.label (F t) 1 = step V.label (V.H x (shift x (arc d N t))) 1 :=
    (ht.eventually hM.flags).mono fun _ ht => ht.2.2 1
  have hGy : ∀ᶠ t in 𝓝 0, step V.label (G t) 1 = step V.label (V.H y (shift y (arc d N t))) 1 :=
    (ht.eventually hM'.flags).mono fun _ ht => ht.2.2 1
  have hlink : Link σ (M ∘ a) (M' ∘ a) := by
    intro i j n
    refine related_iff.mpr ⟨(hM.analytic i j).comp_of_eq ha (arc_zero ..),
      (hM'.analytic i j).comp_of_eq ha (arc_zero ..), fun k _ => ?_⟩
    have hp := polynomial_path (hM.analytic i j) (hM'.analytic i j) (fun v l => hm v i j l)
      (fun i => Polynomial.X ^ exponent d N i) (by intro i; simp [exponent]) k
    simpa only [Polynomial.map_pow,Polynomial.map_X,Polynomial.eval_pow,Polynomial.eval_X] using hp.symm
  have hE := isUnit_iff_ne_zero.mpr he
  have hl : Link σ F (fun t => E⁻¹ * G t) := by
    have hh : B.map σ = E⁻¹ * (E * B.map σ) := (nonsing_inv_mul_cancel_left _ _ hE).symm
    simpa only [F,G,Function.comp_apply,mul_assoc] using Link.mul (link_fixed hh) hlink
  have hF₀ := (hFx).self_of_nhds
  rw [arc_zero, shift_zero] at hF₀
  obtain ⟨k, hk⟩ := hk
  obtain ⟨j, hj, hj₀⟩ := projected_column (V.polarized x x (V.covers x)).basis hH hP hF₀ hk
  let u := fun t => P.q.mulVec ((F t).col j)
  let v := fun t => P'.q.mulVec ((G t).col j)
  have hmat : P.q * E⁻¹ = S * P'.q := by
    have h := congrArg (fun M => S * M * E⁻¹) hq
    simpa only [Matrix.mul_assoc, mul_nonsing_inv _ hE, Matrix.mul_one,
      mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hs)] using h.symm
  have hjet : LineJets σ u (fun t => S.mulVec (v t)) := by
    intro l n
    have h := related_sum (fun k => (Related.const (P.q l k)).mul (hl k j n)) Finset.univ
    change Related σ n (fun t => u t l)
      (fun t => (P.q.map σ).mulVec (E⁻¹.mulVec ((G t).col j)) l) at h
    simpa only [P.rational_q, mulVec_mulVec, hmat, v] using h
  have hu' : AnalyticAt ℂ u 0 := analyticAt_pi_iff.mpr fun l => (hjet l 0).first
  have hv' : AnalyticAt ℂ v 0 := by
    have h : AnalyticAt ℂ (fun t => S⁻¹.mulVec (S.mulVec (v t))) 0 :=
      analyticAt_pi_iff.mpr fun l => by
        change AnalyticAt ℂ (fun t => ∑ k, S⁻¹ l k * S.mulVec (v t) k) 0
        exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (hjet k 0).second
    simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs), one_mulVec] using h
  have hv₀ : v 0 ≠ 0 := by
    intro h
    apply hj₀
    funext l
    have hh := (hjet l 1).eq 0 (by decide)
    simpa [h] using hh.symm
  exact ⟨F, G, j, hj, hFx, hGy, hu', hj₀, hv', hv₀, hjet⟩

variable {z : (obj p hp).X} (D : V.MonodromySplit (obj p hp).smooth z)
local notation "U" => D.moving.variation

/-- Split the source into local ternary factors and match them
with factors at the conjugate point. The source decomposition
also recovers the whole fiber through its sections. -/
theorem block_comparison {E : Mat D.s}
    (h : TernaryIdeals (A := obj p hp) D) (ht : E ∈ D.E.bracketGroup)
    (hj : Generic.Matches U x U y σ E) :
    ∃ (n : ℕ) (X Y : Fin n → BlockRay D.s) (S : Fin n → Mat 3),
      Splits (fun i => (X i).frame) (fun i => (X i).proj) (U).label ((U).H x x) ∧
      (∀ i, BlockRay.Comparison (X i) (Y i) σ (S i)) ∧
      ∀ i, (Y i).proj.q * E = (S i)⁻¹ * (X i).proj.q := by
  obtain ⟨N, hN⟩ := detects_order D
  obtain ⟨n, L, hL, hsum⟩ := h.projections
  have hr (i : Fin n) : ∃ (X Y : BlockRay D.s) (S : Mat 3), X.proj = (L i).proj ∧
      WeightZeroMap X.proj.q (U).label ((U).H x x) X.frame.label X.frame.H ∧
      WeightZeroMap X.proj.sectionMap X.frame.label X.frame.H (U).label ((U).H x x) ∧
      BlockRay.Comparison X Y σ S ∧ Y.proj.q * E = S⁻¹ * X.proj.q := by
    obtain ⟨I, hI, hP⟩ := hL i
    obtain ⟨K, hK, hmap⟩ := image_simple (A := obj p hp) D hI ht
    obtain ⟨R, hQ⟩ := exists_supported_of_finrank (A := obj p hp) D K (h K hK).1 (h K hK).2
    have hpi : IdealQuotient (A := obj p hp) D I (L i).proj := ⟨hP.image, hP.kills⟩
    have hqi : IdealQuotient (A := obj p hp) D K R.proj := ⟨hQ.image, hQ.kills⟩
    obtain ⟨S, hS, hq⟩ := hpi.comparison hqi ht hmap
    obtain ⟨a, A, ha⟩ := exists_frame (A := obj p hp) D I (L i) x hI hP
    obtain ⟨b, B, hb⟩ := exists_frame (A := obj p hp) D K R y hK hQ
    have sa := shape_of_frame (A := obj p hp) D h ha
    have sb := shape_of_frame (A := obj p hp) D h hb
    obtain ⟨F, G, j, hj, hF, hG, hu, hu₀, hv, hv₀, hjet⟩ :=
      linked_columns ht.1 hj N hS hq ha.self.2.1.basis sa.top ha.self.2.2.2
    obtain ⟨X, hX, hXa, hXA, hXu⟩ := block_ray D h.visible hN hI hpi sa ha hF hj hu hu₀
    obtain ⟨Y, hY, _, _, hYv⟩ := block_ray D h.visible hN hK hqi sb hb hG hj hv hv₀
    refine ⟨X, Y, S, hX, ?_, ?_, ⟨hS, by rwa [hXu, hYv]⟩, by rwa [hX, hY]⟩
    · rw [hX, hXa, hXA]; exact ha.self.2.2.1
    · rw [hX, hXa, hXA]; exact ha.self.2.2.2
  choose X Y S hp' hs hl hc hq using hr
  exact ⟨n, X, Y, S, ⟨hs, hl, by simpa only [hp'] using hsum⟩, hc, hq⟩

end
end ZilberPink.Coordinates.Descent

/-!
## Centering comparisons over finitely many complex parameters

Choose a normalized flag germ and finitely many coefficients of
its Taylor series along a determining arc. Automorphisms fixing
these coefficients, the adapted basis and the center match the
germ to itself. The filtered comparison can then change center.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal GradingProjector Fuchsian.SpinSquare Dimension FlagJets FlagJets.Recenter Matrix Set
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

/-- Matching an integral bracket semilinearly makes the linear
part of the comparison a bracket automorphism. -/
theorem bracket_of_intertwines {σ : ℂ ≃+* ℂ} {E : Mat D.s}
    (he : E.det ≠ 0) (ht : Generic.Intertwines σ J J E) : E ∈ D.E.bracketGroup := by
  refine ⟨he, fun u v => ?_⟩
  have h := ht (σ.symm ∘ u) (σ.symm ∘ v)
  have hh (w : Vec D.s) : σ ∘ (σ.symm ∘ w) = w := funext fun _ => σ.apply_symm_apply _
  simpa only [D.E.adjoint_mulVec, D.conjugate_br, hh] using h

/-- There is no algebraicity condition on the principal open and
no restriction on the rank or simple ideals. The parameter set
can contain transcendental numbers. -/
theorem finite_parameters_jets :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ x : part p, ∃ (y : part p) (E : Mat D.s),
        σ ∘ coord x = coord y ∧ E ∈ D.E.bracketGroup ∧ Generic.Matches U x U y σ E := by
  classical
  let B := (U).H z z
  have hb : B.det ≠ 0 := ((U).polarized z z ((U).covers z)).basis
  obtain ⟨F,hF⟩ := exists_normalized U z hb (fun _ => rfl)
  obtain ⟨N,_,hN⟩ := exists_order (U).label (max p.totalDegree p.totalDegree)
  obtain ⟨A,hA⟩ := finite_parameters_image (A := obj p hp) (obj p hp).M.regular_id
  let H : Fin D.s × Fin D.s × Fin (length d N+1) → ℂ :=
    fun a => arcJet N F a.1 a.2.1 a.2.2
  let S := A ∪ Finset.univ.image (coord z) ∪ Finset.univ.image (Function.uncurry B) ∪ Finset.univ.image H
  refine ⟨S,fun σ hs x => ?_⟩
  have hz (i) : σ (coord z i) = coord z i := hs _ (by simp [S])
  have hB : B.map σ = B := by
    ext i j
    exact hs _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i,j)))))
  have hj (i j) (k) (hk : k ≤ length d N) : σ (arcJet N F i j k) = arcJet N F i j k :=
    hs _ (Finset.mem_union_right _ (Finset.mem_image_of_mem H
      (Finset.mem_univ (i,j,⟨k,by omega⟩))))
  obtain ⟨y,hy⟩ := hA σ (fun c hc => hs c (by simp [S,hc])) x
  have hw : difference z y = σ ∘ difference z x := by
    funext i
    change coord y i - coord z i = σ (coord x i - coord z i)
    rw [map_sub,hz]
    exact congrArg (· - coord z i) (congrFun hy i).symm
  have hi : Generic.Intertwines σ J J (B * (B.map σ)⁻¹) := by
    rw [hB,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb)]
    intro u v
    simp only [one_mulVec,D.E.adjoint_mulVec,D.conjugate_br]
  obtain ⟨E,he,ht,hj⟩ := Generic.move_of_arc σ rfl hN hF hF hj D.flat_bracket D.flat_bracket hi hw
  exact ⟨y,E,hy,bracket_of_intertwines D he ht,hj⟩

/-- No chart or rational basis is needed in this test. -/
theorem rational_of_bracket_jets (h : TernaryIdeals (A := obj p hp) D)
    {σ : ℂ ≃+* ℂ} {x y : part p} {E : Mat D.s}
    (ht : E ∈ D.E.bracketGroup) (hj : Generic.Matches U x U y σ E) :
    RationalSpace (carried E ((U).pointLieSpace x)) := by
  obtain ⟨n,X,Y,S,hh,hc,hq⟩ := block_comparison D h ht hj
  exact rational_of_compared_blocks ((U).polarized x x ((U).covers x)) ht.1 hh hc hq

/-- One finite list works for every point. Its entries can be
transcendental even if a smaller field would suffice. -/
theorem ternary_jet_comparisons (h : TernaryIdeals (A := obj p hp) D) :
    ∃ S : Finset ℂ, ∀ K : IntermediateField ℚ ℂ, (∀ c ∈ S, c ∈ K) →
      RationalJetComparisons (hp := hp) U K := by
  obtain ⟨S,hS⟩ := finite_parameters_jets D
  refine ⟨S,fun K hK σ hσ x => ?_⟩
  obtain ⟨y,E,he,ht,hj⟩ := hS σ (fun c hc => hσ c (hK c hc)) x
  exact ⟨y,E,he,ht.1,hj,rational_of_bracket_jets D h ht hj⟩

end
end ZilberPink.Coordinates.Descent

/-!
## Betti comparison over a single number field

Each simple monodromy ideal is rational and three-dimensional.
Both monodromy and the comparison may permute these ideals.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal GradingProjector Fuchsian.SpinSquare Dimension FlagJets.Recenter Set
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    {V : Variation (obj p hp).M r} {z : (obj p hp).X}
    (D : V.MonodromySplit (obj p hp).smooth z)
local notation "U" => D.moving.variation

theorem ZariskiPresentation.rational_of_simple_blocks
    (T : ZariskiPresentation (hp := hp) U (D.E.adjointMap ℂ))
    (h : TernaryIdeals (A := obj p hp) D) : T.RationalTransport := by
  intro σ hs x y he
  exact rational_of_bracket_jets D h
    (bracket_of_intertwines D (T.transport_det hs he) (T.transport_intertwines hs he))
    (T.transport_jets hs he)

theorem zariski_rational_of_ternary (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : TernaryIdeals (A := obj p hp) D) :
    ∃ T : ZariskiPresentation (hp := hp) U (D.E.adjointMap ℂ), T.RationalTransport := by
  obtain ⟨T⟩ := zariski_of_small_ideals D ha (.inr h)
  exact ⟨T,T.rational_of_simple_blocks D h⟩

open WeightedVariation

/-- On any smooth model it suffices to test the moving summands.
No independence or neatness hypothesis is needed. -/
theorem ternary_of_small_factors {w : ℤ} {A : ModelObj} {u : A.X}
    (L : List (WeightedVariation A.M w))
    (hr : ∀ W ∈ L, 0 < W.V.data.p (whole A.X) → W.r ≤ 3 ∨ W.V.monodromyDimension u ≤ 5)
    (E : (sum L).V.MonodromySplit A.smooth u) : TernaryIdeals (A := A) E := by
  have ht : ∀ W ∈ L, W.V.monodromyDimension u ≤ 5 := by
    intro W hW
    by_cases hm : 0 < W.V.data.p (whole A.X)
    · rcases hr W hW hm with hr | hr
      · obtain ⟨x,hx⟩ := SpinSweep.smallMoving_of_rank (B := A) W (fun _ => hr) hm
        exact (W.V.monodromyDimension_constant (A := A) u x).le.trans hx
      exact hr
    rw [W.V.monodromyDimension_zero_of_period_zero (A := A) u
      ((le_of_not_gt hm).antisymm (Int.natCast_nonneg _))]
    decide
  exact ternary_sum (S := A) L ht E

end
end ZilberPink.Coordinates.Descent

/-!
## An example with a loss of two
-/

namespace ZilberPink.Coordinates.Descent

open Legendre Legendre.PeriodSquare.AffineGraph AffinePrincipal MvPolynomial Module
open private SmallMaps SmallMaps.add SmallMaps.ternary small_single rank_two
  from ZilberPink.FilteredLie.Gluing

noncomputable section

set_option maxHeartbeats 1600000 in
/-- The pair of Legendre parameters `t, 2t-2` has six-dimensional
monodromy. At `t=2` both factors have CM and the moving adjoint
loses two orbit dimensions. Rational transport holds at every point. -/
theorem legendre_rational_transport_at_loss :
    ∃ (p : PrimeChart.Pol 1) (hp : p ≠ 0) (f : part p → AffineLine.Space (poles 2 (-2)))
      (hf : (model p).RegularInCharts (AffineLine.model (poles 2 (-2))) f),
      PrimeChart.ArithmeticProjection.Algebraic p ∧ Function.Surjective f ∧
      (∀ x, AffineLine.coord (f x) = coord x 0) ∧
      let V : Variation (obj p hp).M 4 := (system (a := 2) two_ne_zero (-2)).pullback hf
      ∃ (x : (obj p hp).X) (D : V.MonodromySplit (obj p hp).smooth x),
        coord x 0 = 2 ∧ V.monodromyDimension x = 6 ∧
        D.moving.variation.highOrbitLoss (B := obj p hp) x ∧
        ∃ T : ZariskiPresentation (hp := hp) D.moving.variation (D.E.adjointMap ℂ), T.RationalTransport := by
  let p : PrimeChart.Pol 1 := MvPolynomial.map (algebraMap ℚ ℂ)
    (X 0 * (X 0 - 1) * ((2 * X 0 - 2) * (2 * X 0 - 2 - 1)))
  have ha : PrimeChart.ArithmeticProjection.Algebraic p := by
    intro e
    simp only [p, MvPolynomial.coeff_map]
    exact isAlgebraic_algebraMap _
  have h₂ : eval (fun _ => (2 : ℂ)) p ≠ 0 := by norm_num [p]
  have hp : p ≠ 0 := fun h => h₂ (by rw [h, map_zero])
  let P := poles 2 (-2)
  have ht (v : Vec 1) : eval v p = 0 ↔ v 0 ∈ P := by
    simp [p, P, PeriodSquare.AffineGraph.poles, twice, Legendre.Parameter.mem_branches two_ne_zero,
      ←sub_eq_add_neg, sub_eq_zero, or_assoc]
  let A := obj p hp
  let B := ClosedFamily.plane P
  let f (x : part p) := AffineLine.of ((back p x).val 0) (mt (ht _).mpr (back p x).property)
  have hd : Function.Surjective f := by
    intro t
    let v : region p := ⟨fun _ => AffineLine.coord t, mt (ht _).mp (AffineLine.coord_notMem t)⟩
    exact ⟨into p v, AffineLine.coord_injective (by simp [f, v])⟩
  have hf : A.M.RegularInCharts B.M f := by
    change (model p).RegularInCharts (AffineLine.model P) f
    refine fun _ => ⟨Set.univ, 0, 0, X, fun _ => 1, isOpen_univ, Set.mem_univ _, fun u _ =>
      ⟨nonzero _ _, by simp, fun i => ?_⟩⟩
    simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, div_one, true_and, eval_X]
    rw [AffineLine.chart_zero]
    fin_cases i
    · exact (div_self (nonzero p u)).symm
    exact AffineLine.coord_of ..
  let W : Variation B.M 4 := system two_ne_zero (-2)
  let U := W.pullback hf
  let x := into p ⟨fun _ => 2, h₂⟩
  have hx : coord x 0 = 2 := by simp [x, coord]
  obtain ⟨D⟩ := U.exists_monodromySplit_smooth A.smooth x
  have he := W.pullback_monodromy_lie_of_dense (A := A) (B := B) hf hd.denseRange x
  have hr : U.monodromyDimension x = 6 :=
    (congrArg (fun M : Submodule ℂ (Mat 4) => finrank ℂ M) he).trans
      (ranks (a := 2) two_ne_zero (-2) (by norm_num) (f x)).1
  have hu : SmallMaps (S := A) U x := by
    unfold SmallMaps U
    rw [he]
    exact SmallMaps.add (S := B) (V := (left (a := 2) (-2)).variation)
      (W := (right (a := 2) two_ne_zero (-2)).variation) rfl
      (small_single (rank_two le_rfl)) (small_single (rank_two le_rfl))
  have h := SmallMaps.ternary hu D
  refine ⟨p, hp, f, hf, ha, hd, fun _ => AffineLine.coord_of .., x, D, hx, hr, ?_,
    zariski_rational_of_ternary D ha h⟩
  have h₀ : U.pointOrbitRank x = 0 := by
    have hfx : AffineLine.coord (f x) = 2 := (AffineLine.coord_of ..).trans hx
    apply ((left (a := 2) (-2)).rank_zero_pair (right (a := 2) two_ne_zero (-2)) (f x)).mpr
    change AffineLine.coord (f x) ∈ exceptional ∧ 2 * AffineLine.coord (f x) + -2 ∈ exceptional
    norm_num [hfx, two_exceptional]
  have hz := (U.endSubsystem_representation A.smooth x D.moving).orbit_le (point x)
  rw [U.domain_point, h₀] at hz
  have hg := h.domain_eq
  have hs := D.rank_eq.trans hr
  change D.moving.variation.data.a (point x) + 2 ≤ D.moving.variation.data.a (whole A.X)
  omega

end
end ZilberPink.Coordinates.Descent
