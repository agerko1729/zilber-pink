import ZilberPink.RationalCurves.Ternary

/-!
# Recovering a variation from spanning subsystems

The integral lattices need only span rationally. The Hodge
quotient uses a rational right inverse of the matrix of all
inclusions, without requiring joint saturation.
-/

namespace ZilberPink.Coordinates

open Matrix Set Function HodgeSum WeightedVariation
open scoped ComplexOrder
noncomputable section

variable {r s t : ℕ}

private theorem rational_right_inverse (A : Matrix (Fin r) (Fin s) ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hs : A.mulVecLin.range = ⊤) :
    ∃ P : MTQuotient s r, P.q = A := by
  have ht : A.conjTranspose = A.transpose := by
    ext i j
    exact congrFun (congrFun (h (starRingAut (R:=ℂ))) j) i
  let C := A * A.transpose
  have hu : IsUnit C.det := by
    have hr : C.mulVecLin.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change C.rank = Module.finrank ℂ (Vec r)
      rw [show C = A * A.conjTranspose from by rw [ht],rank_self_mul_conjTranspose]
      change Module.finrank ℂ A.mulVecLin.range = _
      rw [hs,finrank_top]
    exact (isUnit_iff_isUnit_det _).mp (mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp hr))
  refine ⟨⟨A,A.transpose*C⁻¹,?_,h,?_⟩,rfl⟩
  · rw [← Matrix.mul_assoc]
    exact C.mul_nonsing_inv hu
  intro σ
  have hc : C.map σ = C := by simp only [C,Matrix.map_mul,transpose_map,h]
  have hi : (C⁻¹).map σ = C⁻¹ := (EndHodge.map_inv σ.toRingHom hu.ne_zero).trans (congrArg Inv.inv hc)
  rw [Matrix.map_mul,transpose_map,h,hi]

namespace Variation.Subsystem

variable {S : ModelObj} {V : Variation S.M r}

private structure Inclusion (U : WeightedVariation S.M 0) (V : Variation S.M r) where
  A : Matrix (Fin r) (Fin U.r) ℂ
  rat : ∀ σ : ℂ ≃+* ℂ, A.map σ = A
  torus : ∀ i x, x ∈ U.V.patch i → x ∈ V.patch i →
    WeightZeroMap A U.V.label (U.V.H i x) V.label (V.H i x)

private theorem Inclusion.combine {U W : WeightedVariation S.M 0}
    (F : Inclusion (S:=S) U V) (G : Inclusion (S:=S) W V) :
    ∃ H : Inclusion (S:=S) (U.plus W) V, F.A.mulVecLin.range ⊔ G.A.mulVecLin.range ≤ H.A.mulVecLin.range := by
  let C : Matrix (Fin r) (Fin (U.r+W.r)) ℂ := fun i => Fin.append (F.A i) (G.A i)
  have he (v : Vec (U.r+W.r)) :
      C.mulVec v = F.A.mulVec (left v) + G.A.mulVec (right v) := by
    ext j
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_add,C,left,right]
  refine ⟨⟨C,?_,?_⟩,?_⟩
  · intro σ
    change C.map σ = C
    ext i j
    induction j using Fin.addCases with
    | left j => simpa only [Matrix.map_apply,C,Fin.append_left] using congrFun (congrFun (F.rat σ) i) j
    | right j => simpa only [Matrix.map_apply,C,Fin.append_right] using congrFun (congrFun (G.rat σ) i) j
  · intro i x hx hv z hz
    change C * torusOperator 0 (Fin.append U.V.label W.V.label) (block (U.V.H i x) (W.V.H i x)) z =
      torusOperator 0 V.label (V.H i x) z * C
    rw [torus_block _ _ _ (U.V.polarized i x hx.1).basis (W.V.polarized i x hx.2).basis]
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [←mulVec_mulVec,←mulVec_mulVec,he,he,left_mulVec,right_mulVec,mulVec_add]
    simp only [mulVec_mulVec,F.torus i x hx.1 hv z hz,G.torus i x hx.2 hv z hz]
  intro v hv
  obtain ⟨_,⟨u,rfl⟩,_,⟨w,rfl⟩,hw⟩ := Submodule.mem_sup.mp hv
  refine ⟨Fin.append u w,?_⟩
  change C.mulVec _ = _
  rw [he,left_append,right_append]
  exact hw

variable {I : Type} {d : I → ℕ} {E : (i : I) → IntegralEmbedding r (d i)}
  (D : (i : I) → V.Subsystem (E i))

private theorem columns (L : List I) :
    ∃ H : Inclusion (S:=S) (sum (L.map (fun i => (D i).weighted))) V,
      ∀ i ∈ L, (E i).space ≤ H.A.mulVecLin.range := by
  induction L with
  | nil =>
    refine ⟨⟨0,fun σ => by ext; exact map_zero σ,?_⟩,by simp⟩
    intro i x _ _ z _
    rw [Matrix.zero_mul,Matrix.mul_zero]
  | cons i L ih =>
    obtain ⟨G,hG⟩ := ih
    let F : Inclusion (S:=S) (D i).weighted V :=
      ⟨(E i).A,(E i).rational_A,fun j x _ hx => (D i).compatible j x hx⟩
    obtain ⟨H,h⟩ := F.combine G
    refine ⟨H,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hj
    · exact le_sup_left.trans h
    exact (hG j hj).trans (le_sup_right.trans h)

theorem spanning_quotient [Fintype I] (hw : V.weight = 0) (hs : (⨆ i, (E i).space) = ⊤) :
    (sum (Finset.univ.toList.map (fun i => (D i).weighted))).V.LocalHodgeQuotient V := by
  let U := sum (Finset.univ.toList.map (fun i => (D i).weighted))
  obtain ⟨H,hH⟩ := columns (S:=S) D Finset.univ.toList
  have ht : H.A.mulVecLin.range = ⊤ := eq_top_iff.mpr (hs ▸ iSup_le fun i => hH i (by simp))
  obtain ⟨P,hP⟩ := rational_right_inverse H.A H.rat ht
  refine ⟨U.weight.trans hw.symm,fun x => ⟨x,x,P,?_⟩⟩
  refine ((U.V.openPatch x x (U.V.covers x)).and (V.openPatch x x (V.covers x))).mono fun y hy => ?_
  refine ⟨hy.1,hy.2,?_⟩
  change P.Compatible U.V.weight U.V.label (U.V.H x y) V.label (V.H x y)
  rw [U.weight,MTQuotient.Compatible,hP]
  exact H.torus x y hy.1 hy.2

end Variation.Subsystem
end
end ZilberPink.Coordinates

/-!
# Zilber–Pink with rational three-dimensional ideals

There is no bound on the rank or the weight of the original variation.
Only the simple ideals in the moving adjoint have prescribed dimension.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Set AffineLine WeightedVariation SpinSweep
noncomputable section

variable {S : ModelObj} {r : ℕ} {V : Variation S.M r} {z : S.X} {D : V.MonodromySplit S.smooth z}

/-- Each loop-invariant ideal gives an integral subsystem. Adjoin
the stationary part and preserve orbit dimensions on all closed inputs. -/
theorem TernaryIdeals.ideal_list {w : ℤ} {W : WeightedVariation S.M w}
    {D : W.V.MonodromySplit S.smooth z} (h : TernaryIdeals (A:=S) D)
    (hh : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J →
      ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)) :
    ∃ L : List (WeightedVariation S.M 0),
      (∀ T ∈ L, 0 < T.V.data.p (whole S.X) →
        ∃ (E : IntegralEmbedding D.s 3) (A : D.moving.variation.Subsystem E), T = A.weighted) ∧
        Preserves (B:=S) W (sum L) := by
  classical
  obtain ⟨n,J,hJ,ht,_⟩ := FrickeIdeal.ideal_decomposition D
  choose E hE hA using fun i => ideal_subsystem (S:=S) D (J i) h (hJ i) (hh (J i) (hJ i))
  let A := fun i => Classical.choice (hA i)
  let L := (Finset.univ : Finset (Fin n)).toList.map (fun i => (A i).weighted)
  have he : (⨆ i, (E i).space) = ⊤ := by simpa only [hE] using ht
  have hr : D.moving.variation.LocalHodgeRepresentation (sum L).V := by
    apply representation_sum
    intro T hT
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hT
    apply Variation.LocalHodgeQuotient.representation
    refine ⟨rfl,fun x => ?_⟩
    obtain ⟨P,_,hP⟩ := (A i).projection x
    let M := D.moving.variation
    exact ⟨x,x,P,(M.openPatch x x (M.covers x)).mono (fun y hy => ⟨hy,hy,hP y hy⟩)⟩
  have hq := Variation.Subsystem.spanning_quotient (S:=S) A rfl he
  have hm : Preserves (B:=S) D.moving.weighted (sum L) := Preserves.of_both hr hq.representation
  let C := D.fixed.weighted
  have hc : C.V.data.p (whole S.X) = 0 := D.zero
  refine ⟨L ++ [C], ?_, ?_⟩
  · intro T hT hp
    rcases List.mem_append.mp hT with hT | hT
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hT
      exact ⟨E i,A i,rfl⟩
    rw [List.mem_singleton.mp hT,hc] at hp
    exact (lt_irrefl _ hp).elim
  rw [sum_append,sum_singleton]
  exact (Preserves.joint (B:=S) (U:=W) D).trans (hm.plus (Preserves.of_both (.refl _) (.refl _)))

/-- Unipotent generators give split reference lattices on the whole base. -/
theorem TernaryIdeals.split_with_fixed {w : ℤ} {W : WeightedVariation S.M w}
    {D : W.V.MonodromySplit S.smooth z} (h : TernaryIdeals (A:=S) D)
    (hg : D.moving.variation.UnipotentGenerators z) :
    ∃ L : List (WeightedVariation S.M 0),
      (∀ T ∈ L, 0 < T.V.data.p (whole S.X) → SplitTernary (S:=S) T) ∧
        Preserves (B:=S) W (sum L) := by
  obtain ⟨L,hL,hr⟩ := h.ideal_list (W:=W) (fun J hj => D.preserves_ideal_of_unipotent_generators J hj hg)
  refine ⟨L, ?_, hr⟩
  intro T hT hp
  obtain ⟨E,A,rfl⟩ := hL T hT hp
  obtain ⟨G,hG,hu⟩ := hg.subsystem A
  exact split_of_unipotent_generators (S:=S) rfl hp z G hG hu

/-- The original fixed part may have arbitrary rank. -/
theorem TernaryIdeals.pullback_of_line (h : TernaryIdeals (A:=S) D)
    (hg : D.moving.variation.UnipotentGenerators z)
    {P : Finset ℂ} {f : Space P → S.X} (hf : (model P).RegularInCharts S.M f)
    (hs : Function.Surjective f) : Variation.PullbackZilberPink (A:=S) V := by
  obtain ⟨L,hL,he⟩ := h.split_with_fixed (W:=V.asWeighted) hg
  have hi := split_ternary_of_surjective_line (S:=S) hf hs L hL
  apply V.pullbackZilberPink_iff.mpr
  exact ((sum L).V.pullbackZilberPink_iff.mp hi).shift 0 (fun Y => (he.orbit Y).trans (add_zero _).symm)

variable {d : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {φ : (AffinePrincipal.obj p hp).X → S.X}

/-- In the neat case, unipotent generators are only used on a line. -/
theorem TernaryIdeals.on_lines (h : TernaryIdeals (A:=S) D)
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z)) :
    Variation.FiniteOnLines (S := S) V := by
  have hex : ∃ L : List (WeightedVariation S.M 0),
      (∀ T ∈ L, 0 < T.V.data.p (whole S.X) → SplitTernary (S:=S) T ∨
        (T.r = 3 ∧ NeatLevel (T.V.monodromyGroup z))) ∧ Preserves (B:=S) V.asWeighted (sum L) := by
    rcases hg with hu | hn
    · obtain ⟨L,hL,he⟩ := h.split_with_fixed (W:=V.asWeighted) hu
      exact ⟨L,fun T hT hp' => .inl (hL T hT hp'),he⟩
    obtain ⟨L,hL,he⟩ := h.ideal_list (W:=V.asWeighted) (fun J hj => D.preserves_ideal_of_neat J hj hn)
    refine ⟨L,?_,he⟩
    intro T hT hp'
    obtain ⟨E,A,rfl⟩ := hL T hT hp'
    exact .inr ⟨rfl,hn.subsystem A⟩
  obtain ⟨L,hL,he⟩ := hex
  exact Variation.FiniteOnLines.of_orbit V
    (fun _ _ hf => ternary_on_line hf L z hL) he.orbit

theorem TernaryIdeals.period_curve (h : TernaryIdeals (A:=S) D)
    (hg : D.moving.variation.UnipotentGenerators z ∨ NeatLevel (D.moving.variation.monodromyGroup z))
    (hφ : (AffinePrincipal.obj p hp).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    (hd : V.data.p (whole S.X) ≤ 1) : Variation.PullbackZilberPink (A:=S) V :=
  V.finite_of_period_lines hφ hs hd (fun P f hf _ => h.on_lines hg P f hf)

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

namespace ZilberPink.Coordinates.BKU

open Set AffineLine DomainQuotient Fuchsian.SpinSquare.Dimension
noncomputable section

/-- Both atypicality tests, including the singularity of the
actual period image at the given arithmetic level. -/
theorem unipotent_ternary_ideals {P : Finset ℂ} {r : ℕ}
    (D : StalkVariation (model P) r) (z : Space P)
    (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel (smooth P) z Γ) (hp : IsProperMap (D.atlas.hodgePeriodMap hg (smooth P)))
    (T : D.atlas.MonodromySplit (smooth P) z) (ht : TernaryIdeals (A:=LineProduct.base P) T)
    (hu : D.atlas.UnipotentGenerators z) :
    (maximalMembers (atypical D.atlas hg)).Finite ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ := by
  have hf := ht.pullback_of_line (hu.moving T) (model P).regular_id Function.surjective_id
  exact of_pullbackZilberPink (S:=LineProduct.base P) hf z Γ hg hl hp

/-- These are the level and properness hypotheses in `BKU.Conjecture`.
The only extra condition on the input variation is on the ideals. -/
theorem neat_ternary_ideals {P : Finset ℂ} {r : ℕ}
    (D : StalkVariation (model P) r) (z : Space P)
    (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hi : Γ ≤ D.atlas.integralIdentityGroup (smooth P) z)
    (hf : Γ.relIndex (D.atlas.integralGenericGroup (smooth P) z) ≠ 0) (hn : NeatLevel Γ)
    (hp : IsProperMap (D.atlas.hodgePeriodMap hg (smooth P)))
    (T : D.atlas.MonodromySplit (smooth P) z) (ht : TernaryIdeals (A:=LineProduct.base P) T) :
    (maximalMembers (atypical D.atlas hg)).Finite ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ := by
  have hl := D.atlas.arithmeticLevel_of_connected (smooth P) z hi hf
  exact unipotent_ternary_ideals D z Γ hg hl hp T ht (unipotentGenerators_of_neat _ z (hn.mono hg))

/-- Rational three-dimensional moving ideals on a base parametrized
by an affine principal open. The period image has dimension at most one. -/
theorem ternary_period_curve {S : ModelObj} {d r : ℕ}
    {q : PrimeChart.Pol d} {hq : q ≠ 0} {φ : (AffinePrincipal.obj q hq).X → S.X}
    (hφ : (AffinePrincipal.obj q hq).M.RegularInCharts S.M φ) (hs : DenseRange φ)
    (D : StalkVariation S.M r) (hd : D.atlas.data.p (whole S.X) ≤ 1) (z : S.X)
    (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel S.smooth z Γ) (hp : IsProperMap (D.atlas.hodgePeriodMap hg S.smooth))
    (T : D.atlas.MonodromySplit S.smooth z) (ht : TernaryIdeals (A:=S) T)
    (hu : D.atlas.UnipotentGenerators z ∨ NeatLevel (D.atlas.monodromyGroup z)) :
    (maximalMembers (atypical D.atlas hg)).Finite ∧ ZilberPink.locus (atypical D.atlas hg) ≠ univ :=
  of_pullbackZilberPink (ht.period_curve (hu.imp (fun h => h.moving T) (fun h => h.moving T))
    hφ hs hd) z Γ hg hl hp

end
end ZilberPink.Coordinates.BKU
