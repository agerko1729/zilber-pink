import ZilberPink.RationalCurves.Ternary

/-!
# Moving adjoints of dimension three

A proper rational monodromy subspace would split the adjoint
into two positive ranks. Each part would have monodromy dimension
equal to its rank, hence positive period and rank at least three.
-/

namespace ZilberPink.Coordinates.IrreducibleFactors

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X}

theorem factor_of_three (D : V.MonodromySplit B.smooth z) (h : D.s = 3) :
    Factor (B:=B) z D.moving.weighted := by
  apply factor_of_adjoint D (by omega)
  by_contra hn
  obtain ⟨E⟩ := Variation.exists_partition hn
  have hr := E.ranks.trans (D.rank_eq.symm.trans h)
  have hs := E.spos
  have ht := E.tpos
  let W := E.first.variation
  have hd : W.monodromyDimension z = E.s := E.first.monodromyDimension_of_split
    (A:=B) E.second E.full E.disjoint
  have hp : 0 < W.data.p (whole B.X) := by
    by_contra! hh
    have hz := W.monodromyDimension_zero_of_period_zero (A:=B) z (hh.antisymm (Int.natCast_nonneg _))
    omega
  have := W.monodromyDimension_ge_three B.smooth hp z
  omega

theorem factor_of_two {V : Variation B.M 2} (D : V.MonodromySplit B.smooth z)
    (hp : 0 < V.data.p (whole B.X)) : Factor (B:=B) z D.moving.weighted := by
  apply factor_of_three D
  have hh : D.s ≤ 2*2 := B.moving_rank_le V.asWeighted D
  have hl := V.monodromyDimension_ge_three B.smooth hp z
  have hd := V.monodromy_dimensions B.smooth z
  have he := D.rank_eq
  omega

end ZilberPink.Coordinates.IrreducibleFactors

/-!
# The moving adjoint lattice of a rank-two variation

Positive period forces the moving Lie algebra to be the full
traceless space. Saturation of its integral embedding allows
a unimodular change to the standard split ternary coordinates.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Coordinates Matrix Set
noncomputable section

private def lattice : IntegralEmbedding (2*2) 3 where
  entry := !![0,-1,0;1,0,0;0,0,-1;0,1,0]
  retract := !![0,1,0,0;0,0,0,1;0,0,-1,0]
  left_inv := by decide

private theorem lattice_apply (v : Vec 3) :
    lattice.A.mulVec v = ![-v 1,v 0,-v 2,v 1] := by
  funext i
  fin_cases i <;> simp [lattice,IntegralEmbedding.A,mulVec,dotProduct,Fin.sum_univ_three]

private theorem mem_lattice {u : Vec (2*2)} (h : (EndHodge.unpack (r:=2) u).trace = 0) :
    u ∈ lattice.space := by
  rw [trace_fin_two] at h
  change u 0 + u 3 = 0 at h
  refine ⟨![u 1,u 3,-u 2],?_⟩
  change lattice.A.mulVec _ = u
  rw [lattice_apply]
  funext i
  fin_cases i <;> simp
  exact (eq_neg_of_add_eq_zero_left h).symm

private theorem split_pairing {Q : Square 2 ℚ} (hn : Q.det ≠ 0) (h : ∀ i j, Q i j = -Q j i)
    (v : Vec 3) : pairing (EndHodge.form Q) (lattice.A.mulVec v) (lattice.A.mulVec v) = 2 * quad v := by
  have hd (i : Fin 2) : Q i i = 0 := by linarith only [h i i]
  have hc : Q 1 0 ≠ 0 := by intro he;exact hn (by rw [det_fin_two,he,hd];ring)
  let J : Mat 2 := !![0,-1;1,0]
  have he : Q.map (algebraMap ℚ ℂ) = (Q 1 0 : ℂ) • J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J,hd,h 0 1]
  have hj : J.det ≠ 0 := by simp [J,det_fin_two]
  have hi : J⁻¹ = -J := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply,Fin.sum_univ_two,J]
  let u := lattice.A.mulVec v
  let w := (EndHodge.action J).mulVec u
  have hw : EndHodge.unpack (r:=2) w = J * EndHodge.unpack u * (-J) := by
    rw [←hi]
    exact EndHodge.unpack_mulVec J _ u
  have hw' : w = ![u 3,-u 2,-u 1,u 0] := by
    funext k
    obtain ⟨i,j,rfl⟩ := EndHodge.exists_index (r:=2) k
    have he' := congrFun (congrFun hw i) j
    simp only [EndHodge.unpack,mul_apply,Fin.sum_univ_two] at he'
    fin_cases i <;> fin_cases j <;> simpa [J,Segre.index,finProdFinEquiv] using he'
  rw [pairing_eq_dotProduct,EndHodge.form_map hn,he,EndHodge.action_smul hj (by exact_mod_cast hc)]
  change u ⬝ᵥ w = _
  rw [hw',show u = _ from lattice_apply v]
  simp [dotProduct,Fin.sum_univ_succ,quad]
  ring

variable {S : ModelObj}

private theorem split_restriction {r : ℕ} (E : IntegralEmbedding (2*2) r) (H : E.space = lattice.space)
    (W : Variation S.M r) (hw : W.weight = 0) (z : S.X)
    (Q : Square 2 ℚ) (hn : Q.det ≠ 0) (ha : ∀ i j, Q i j = -Q j i)
    (hf : W.Q z = E.form (EndHodge.form Q)) : SplitTernary (S:=S) ⟨r,W,hw⟩ := by
  have hr : r = 3 := by rw [←E.finrank_space,H,lattice.finrank_space]
  subst r
  let T := E.basisChange lattice H
  let e : RationalChange 3 := {
    l := T.A, v := T.L, vl := T.LA, lv := mul_eq_one_comm.mp T.LA
    l_rat := fun i j => ⟨T.entry i j,by simp [IntegralEmbedding.A]⟩
    v_rat := fun i j => ⟨T.retract i j,by simp [IntegralEmbedding.L]⟩ }
  have hi : e.integral := ⟨fun i j => ⟨T.entry i j,rfl⟩,fun i j => ⟨T.retract i j,rfl⟩⟩
  let D := W.referenceLattice z e (by
    rintro _ ⟨γ,rfl⟩
    exact RationalChange.integral_comp (RationalChange.integral_comp hi (W.transportChange_integral γ)) ⟨hi.2,hi.1⟩)
  have ht : E.A * e.v = lattice.A := IntegralEmbedding.basisChange_A H.symm
  refine ⟨W,hw,rfl,z,D,2,by norm_num,fun v => ?_⟩
  change pairing (e.pushPairing (W.Q z)) v v = _
  rw [RationalChange.pairing_pushPairing,hf,E.pairing_form,mulVec_mulVec,ht]
  exact split_pairing hn ha v

/-- The moving adjoint of any rank-two variation of positive period
dimension admits split integral coordinates, in any weight. -/
theorem elliptic_split {V : Variation S.M 2} {z : S.X} (D : V.MonodromySplit S.smooth z)
    (hp : 0 < V.data.p (whole S.X)) : SplitTernary (S:=S) D.moving.weighted := by
  have ht : derivedSpan (V.genericGroup z) ≤ Transvection.traceless 2 := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A,_,B,_,rfl⟩
    exact Transvection.bracket_traceless A B
  have H : D.E.space = lattice.space := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [D.monodromy]
      exact fun _ hu => mem_lattice (ht (V.monodromySpace_le_derivedSpan S.smooth z hu))
    rw [lattice.finrank_space,D.E.finrank_space,D.rank_eq]
    exact V.monodromyDimension_ge_three S.smooth hp z
  let W := V.based S.smooth z
  obtain ⟨n,he⟩ := V.elliptic_shift hp
  have hb := (W.tateShift n).polarized z z (W.covers z)
  rw [show (W.tateShift n).weight = 1 from he.1] at hb
  exact split_restriction (S:=S) D.E H D.moving.variation rfl z (W.Q z) hb.nondegenerate
    (fun i j => by simpa using hb.parity i j) rfl

end
end ZilberPink.Fuchsian.SpinSquare
