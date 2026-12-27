import ZilberPink.TernaryComparison.Returns

/-!
# Arithmetic equivariance of rational Hodge similitudes and vectors

The conjugation of paired loops gives the equivariance of each rational
similitude preserving the first filtration step. Rational half-turns give
fixation of vectors of type (0, 0). Without a rational middle vector,
every nonzero rational Hodge map out of a ternary block is a similitude.
-/

/-! ## Preservation of ternary Hodge similitudes by two marked sections -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover Matrix CurveAction Filter Set
open PlaneVariation HalfTurns Arithmetic DyadicOrbit.MatrixRows
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b c : punctured P}
    (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (U' : (identityCover P).projection.MarkedPair (mark c) y (S.curveMark hc))
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (δ : Path ((model P).point (mark c)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ)

variable {R : RationalChange 3} {v w : ℂ → Vec 3}
local notation "W" => D.moving.variation

theorem pair_of_rays (hB : Supported D J B) (hJ : IsAtom J) (hC : Supported D K C) (hK : IsAtom K)
    (hv : B.MovingGerm W (mark b) v b.val) (hw : C.MovingGerm W (mark c) w c.val)
    {a : Fin 3 → ℤ} {H : Mat 3}
    (hpol : Polarized 0 a C.Q H) (hshape : Shape a) (hpiece : w c.val ∈ piece a H 1)
    (hR : Cross.Similarity B.Q C.Q R) (hm : Cross.Match v w R.l b.val c.val)
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val) :
    inComplex (S.localAction hc U' δ) ι q * BetweenBlocks.insert B C R.l =
      BetweenBlocks.insert B C R.l * inComplex (S.localAction hb U γ) ι p := by
  let M := Nat.card (Matrix (Fin D.s) (Fin D.s) (ZMod (2^2)))ˣ
  have hpos : 0 < M := Nat.card_pos
  have hM : ∀ g, levelFour (D.rebase (mark b)).moving.variation b (g^M) = 1 := LocalAction.card_power _
  have hN : ∀ g, levelFour (D.rebase (mark c)).moving.variation c (g^M) = 1 := LocalAction.card_power _
  let T := castQ ℚ_[2] R.rationalLeft
  have he : T.map ι = R.l := by
    rw [←R.map_rationalLeft]
    exact Matrix.ext fun i j => map_ratCast ι (R.rationalLeft i j)
  have ht : T.det ≠ 0 := by
    intro hf
    apply R.det_left_ne_zero
    rw [←he, show (T.map ι).det = ι T.det from (ι.map_det T).symm, hf, map_zero]
  have hj := hB.matchedPowers_ramified hJ hC hK M hM hN ι he hv hw hpol hshape hpiece hR hm
  rw [←he]
  exact localAction_pair S hb hc U U' γ δ ι (hB:=hB) (hC:=hC) hpos ht hj hp hq e

/-- Both marked period maps may ramify. -/
theorem section_similitude (hB : Supported D J B) (hJ : IsAtom J) (hC : Supported D K C) (hK : IsAtom K)
    (hR : Cross.Similarity B.Q C.Q R)
    (hF : MapsTo (BetweenBlocks.insert B C R.l).mulVec (step (W).label ((W).H (mark b) (mark b)) 1)
      (step (W).label ((W).H (mark c) (mark c)) 1))
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val) :
    inComplex (S.localAction hc U' δ) ι q * BetweenBlocks.insert B C R.l =
      BetweenBlocks.insert B C R.l * inComplex (S.localAction hb U γ) ι p := by
  obtain ⟨v, a, H, hv, _, hs, hv'⟩ := hB.moving_germ hJ (mark b)
  obtain ⟨w, a', H', hw, ht, he, hw'⟩ := hC.moving_germ hK (mark c)
  refine pair_of_rays S hb hc U U' γ δ ι hB hJ hC hK hv hw he.1 ht hw' hR ?_ hp hq e
  unfold Block.atFrame at hs he
  rw [line_coord] at hs he
  have hu := hs.2.2.maps_piece hs.1.basis ((W).polarized _ _ ((W).covers _)).basis 1 hv'
  have hh := he.2.1.maps_step ((W).polarized _ _ ((W).covers _)).basis he.1.basis 1
    (hF (piece_le_step le_rfl hu))
  rw [mulVec_mulVec, mulVec_mulVec] at hh
  change (BetweenBlocks.restrict B C (BetweenBlocks.insert B C R.l)).mulVec (v b.val) ∈ _ at hh
  rw [BetweenBlocks.restrict_insert] at hh
  exact highest_multiple he.1 ht hw.2.1 hw' hh

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Rational vectors of type (0, 0) in the moving fiber

A nonzero rational middle vector gives a rational half-turn. Commuting
with it preserves the axis. The polarization leaves only a sign.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates AffineLine RiemannCover PathCover HalfTurns Function
noncomputable section

private theorem half_turn_fixed {Q U : Mat 3} {z : Vec 3}
    (hU : U.transpose * Q * U = Q) (hn : polar Q z z ≠ 0)
    (he : Commute U (turn Q z)) : U.mulVec (U.mulVec z) = z := by
  have hz : (turn Q z).mulVec (U.mulVec z) = U.mulVec z := by
    rw [mulVec_mulVec, ←he.eq, ←mulVec_mulVec, turn_axis Q z hn]
  let t := (2 : ℂ)⁻¹ * coeff (polar Q) z (U.mulVec z)
  have ht : U.mulVec z = t • z := by
    calc
      _ = HalfTurns.axis (U.mulVec z) (turn Q z) := by
        rw [HalfTurns.axis, hz, ←two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = _ := by rw [HalfTurns.axis, turn_apply, spin, add_comm, sub_add_cancel, smul_smul]
  have hh := polar_transport Q U z z
  rw [hU, ht, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at hh
  have hs : t*t = 1 := mul_right_cancel₀ hn (by simpa only [mul_assoc, one_mul] using hh.symm)
  rw [ht, mulVec_smul, ht, smul_smul, hs, one_smul]

private theorem middle_fixed {a : Fin 3 → ℤ} {H M : Mat 3} {Q : M3 ℚ} {z u : Vec 3}
    (h : Polarized 0 a Q H) (h₁ : u ∈ piece a H 1) (hz : z ∈ piece a H 0)
    (hr : ∀ i, ∃ q : ℚ, (q : ℂ) = z i) (hM : M.transpose * castQ ℂ Q * M = castQ ℂ Q)
    (hc : ∀ R : RationalChange 3, Cross.Similarity Q Q R → R.l.mulVec u = -u → Commute M R.l) :
    M.mulVec (M.mulVec z) = z := by
  by_cases he : z = 0
  · simp [he]
  choose q hq using hr
  have hq' : castV ℂ q = z := funext hq
  have hstar : star z = z := by ext i; simp [←hq']
  have hp := h.positive 0 z hz he
  rw [hstar, ←Middle.polar_eq_pairing] at hp
  have hn : polar (castQ ℂ Q) z z ≠ 0 := by
    intro he
    rw [he] at hp
    simp at hp
  have hq₀ : polar Q q q ≠ 0 := by
    rw [←hq', cast_pair] at hn
    exact_mod_cast hn
  let R := asChange Q q hq₀
  have hQ : Q.transpose = Q := by ext i j; simpa using h.parity j i
  have hsim : Cross.Similarity Q Q R :=
    ⟨1, one_ne_zero, fun x y => by rw [one_mul]; exact asChange_isom hq₀ hQ x y⟩
  have hR : R.l = turn (castQ ℂ Q) z := by
    change castQ ℂ (turn Q q) = _
    rw [cast_turn, hq']
  have hm : R.l.mulVec u = -u := by
    rw [hR, turn_apply, spin, coeff, Middle.polar_eq_pairing, h.orthogonal _ _ _ _ hz h₁ (by decide)]
    simp
  exact half_turn_fixed hM hn (hR ▸ hc R hsim hm)

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y} {b : punctured P}
local notation "W" => D.moving.variation

theorem vectors_fixed_sq (hT : TernaryIdeals D)
    {U : Mat D.s} (hg : U ∈ (D.rebase (mark b)).moving.variation.genericGroup (mark b))
    (hc : ∀ J B w a H (R : RationalChange 3), IsAtom J → Supported D J B → B.MovingGerm W (mark b) w b.val →
      Polarized 0 a B.Q H → Shape a → w b.val ∈ piece a H 1 →
      Cross.Similarity B.Q B.Q R → Cross.Match w w R.l b.val b.val →
      Commute U (BetweenBlocks.insert B B R.l))
    (v : Vec D.s) (hv : ∀ i, ∃ q : ℚ, (q : ℂ) = v i)
    (hv₀ : v ∈ piece (W).label ((W).H (mark b) (mark b)) 0) : (U^2).mulVec v = v := by
  obtain ⟨n, K, hK⟩ := exists_ternary_blocks D hT
  have hf (j : Fin n) :
      (U^2).mulVec (((K.part j).proj.sectionMap * (K.part j).proj.q).mulVec v) =
        ((K.part j).proj.sectionMap * (K.part j).proj.q).mulVec v := by
    let B := K.part j
    obtain ⟨J, hJ, hB⟩ := hK j
    obtain ⟨w, a, H, hw, hs, hb, hz'⟩ := hB.moving_germ hJ (mark b)
    unfold Block.atFrame at hb
    rw [PlaneVariation.line_coord] at hb
    let z := B.proj.q.mulVec v
    have hz := hb.2.1.maps_piece ((W).polarized _ _ ((W).covers _)).basis hb.1.basis 0 hv₀
    have hr (i) : ∃ q : ℚ, (q : ℂ) = z i := by
      apply rational_of_fixed
      intro σ
      have he (j) : σ (v j) = v j := by obtain ⟨q, hq⟩ := hv j; simp [←hq]
      have hq (i j) : σ (B.proj.q i j) = B.proj.q i j :=
        congrFun (congrFun (B.proj.rational_q σ) i) j
      simp only [z, mulVec, dotProduct, map_sum, map_mul, hq, he]
    obtain ⟨_, hsec, hiso⟩ := (hB.rebase (mark b)).generic_equations hg
    let M := B.proj.l U
    have hfix : M.mulVec (M.mulVec z) = z := by
      apply middle_fixed hb.1 hz' hz hr hiso
      intro R hR hm
      have he := (hc J B w a H R hJ hB hw hb.1 hs hz' hR ⟨-1, by rw [neg_one_smul]; exact hm⟩).eq
      have hc' := congrArg (fun T => B.proj.q * T * B.proj.sectionMap) he
      simp only [BetweenBlocks.insert, Matrix.mul_assoc, B.proj.right_inv, mul_one] at hc'
      change M * R.l = R.l * M
      simpa only [M, MTQuotient.l_apply, ← Matrix.mul_assoc, B.proj.right_inv, one_mul] using hc'
    have he (u) : U.mulVec (B.proj.sectionMap.mulVec u) = B.proj.sectionMap.mulVec (M.mulVec u) := by
      simp only [mulVec_mulVec]
      exact congrArg (fun T => T.mulVec u) hsec
    rw [←mulVec_mulVec v]
    change (U^2).mulVec (B.proj.sectionMap.mulVec z) = B.proj.sectionMap.mulVec z
    rw [pow_two, ←mulVec_mulVec, he, he, hfix]
  have he : v = ∑ j, ((K.part j).proj.sectionMap * (K.part j).proj.q).mulVec v := by
    rw [←sum_mulVec, K.total, one_mulVec]
  rw [he, mulVec_sum]
  exact Finset.sum_congr rfl (fun j _ => hf j)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Fixing all rational vectors of type (0, 0) at an algebraic mark -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover Matrix CurveAction
open Arithmetic DyadicOrbit.MatrixRows
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b : punctured P} (hb : (model P).AlgebraicPoint (mark b))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ)
local notation "W" => D.moving.variation

theorem section_generic {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ) :
    inComplex (S.localAction hb U γ) ι p ∈ (D.rebase (mark b)).moving.variation.genericGroup (mark b) :=
  (D.rebase (mark b)).moving.variation.level_mem_generic (smooth P) (mark b)
    _ (by rw [D.rebase_dyadicPi]; exact S.localAction_image hb U γ) ι p (S.markFour_local hb U γ hp)

theorem section_vectors (hT : TernaryIdeals D)
    {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ) (v : Vec D.s)
    (hv : ∀ i, ∃ q : ℚ, (q : ℂ) = v i)
    (hv₀ : v ∈ piece (W).label ((W).H (mark b) (mark b)) 0) :
    (inComplex (S.localAction hb U γ) ι p).mulVec v = v := by
  let τ := S.localAction hb U γ
  have h₄ := S.markFour_local hb U γ hp
  have hg := section_generic S hb U γ ι hp
  refine PrincipalLevel.fixed_dyadic (onIntegers ι) (onIntegers_injective ι)
    ((PrincipalLevel.mem_levelFour τ p).mp h₄) (by decide : 0 < 2) ?_
  rw [map_pow]
  apply vectors_fixed_sq hT hg _ v hv hv₀
  intro J B w a H R hJ hB hw hF hs hv' hR hm
  exact pair_of_rays S hb hb U U γ γ ι hB hJ hB hJ hw hw hF hs hv' hR hm hp hp rfl

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! A rational operator diagonal in a ternary Hodge basis, with equal outer
eigenvalues, is scalar if the middle line has no nonzero rational vector. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross
open Matrix Coordinates
noncomputable section

variable {a : Fin 3 → ℤ} {B S : Mat 3} {j : Fin 3} {d : Fin 3 → ℂ} {α : ℂ}

/-- An invertible three-by-three matrix cannot vanish off one row and column. -/
private theorem outside (j : Fin 3) (U : Mat 3) (hu : U.det ≠ 0) :
    ∃ l ≠ j, ∃ m ≠ j, U l m ≠ 0 := by
  by_contra! h
  apply hu
  fin_cases j <;> simp [det_fin_three, h]

/-- Comparing the basis with each conjugate leaves the repeated eigenvalue fixed. -/
private theorem repeated_fixed (hB : B.det ≠ 0) (he : S * B = B * diagonal d)
    (hd : ∀ k ≠ j, d k = α) (σ : ℂ ≃+* ℂ) (hs : S.map σ = S) : σ α = α := by
  let U := B⁻¹ * B.map σ
  have h := isUnit_iff_ne_zero.mpr hB
  have hu : U.det ≠ 0 := by
    rw [show U = _ from rfl, det_mul]
    exact mul_ne_zero (isUnit_iff_ne_zero.mp (B.isUnit_nonsing_inv_det h)) (MatrixWords.det_map_aut σ hB)
  have hm : S * B.map σ = B.map σ * diagonal (σ ∘ d) := by
    have hk : (diagonal d).map σ = diagonal (σ ∘ d) := by
      ext l m
      by_cases e : l = m <;> simp [e]
    simpa only [Matrix.map_mul, hs, hk] using congrArg (fun A : Mat 3 => A.map σ) he
  have hh : diagonal d * U = U * diagonal (σ ∘ d) := by
    have hg : diagonal d = B⁻¹ * S * B := by rw [mul_assoc, he, ←mul_assoc, nonsing_inv_mul _ h, one_mul]
    rw [hg, show U = _ from rfl, ←mul_assoc, _root_.mul_assoc (B⁻¹*S), mul_nonsing_inv _ h,
      mul_one, mul_assoc, hm, ←mul_assoc]
  obtain ⟨l, hl, m, hk, h₀⟩ := outside j U hu
  have hv := congrFun (congrFun hh l) m
  rw [diagonal_mul, mul_diagonal, Function.comp_apply, hd l hl, hd m hk, mul_comm α] at hv
  exact mul_left_cancel₀ h₀ hv.symm

theorem scalar_of_middle (hB : B.det ≠ 0) (hj : a j = 0)
    (hn : ∀ v ∈ piece a B 0, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v = 0)
    (hr : ∀ σ : ℂ ≃+* ℂ, S.map σ = S) (he : S * B = B * diagonal d)
    (hd : ∀ k ≠ j, d k = α) : S = α • 1 := by
  let D := S - α • (1 : Mat 3)
  have h := isUnit_iff_ne_zero.mpr hB
  have hy : B⁻¹ * S = diagonal d * B⁻¹ := by
    rw [←mul_one S, ←mul_nonsing_inv B h, ←mul_assoc S, he, ←mul_assoc, ←mul_assoc, nonsing_inv_mul _ h, one_mul]
  have hm (k) : D.col k ∈ piece a B 0 := by
    refine (FiniteMonodromy.mem_columns hB _ _).mpr fun l hl => ?_
    have hlj : l ≠ j := fun e => hl (e.symm ▸ hj)
    change (B⁻¹ * D) l k = 0
    rw [show D = _ from rfl, mul_sub, hy, mul_smul_comm, mul_one, Matrix.sub_apply, diagonal_mul, hd l hlj]
    exact sub_self _
  have hh (k) : D.col k = 0 := by
    refine hn _ (hm k) fun l => rational_of_fixed fun σ => ?_
    have hf : σ (S l k) = S l k := congrArg (fun A : Mat 3 => A l k) (hr σ)
    have ha := repeated_fixed hB he hd σ (hr σ)
    change σ (S l k - α * (1 : Mat 3) l k) = _
    rw [map_sub, map_mul, hf, ha]
    by_cases e : l = k <;> simp [D, Matrix.one_apply, e]
  exact sub_eq_zero.mp (Matrix.ext fun l k => congrFun (hh k) l)

end
end ZilberPink.Fuchsian.SpinSquare.Cross

/-! In a ternary fiber without a rational middle vector, every rational
symmetric form of Hodge type zero is a multiple of the polarization. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross
open Matrix Coordinates Rotation
noncomputable section

variable {Q : Square 3 ℚ} {a : Fin 3 → ℤ} {B K : Mat 3}

theorem form_det (h : Polarized 0 a Q B) : (Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
  change ((algebraMap ℚ ℂ).mapMatrix Q).det ≠ 0
  rw [← RingHom.map_det, map_ne_zero]
  exact h.nondegenerate

private theorem proportions (J : Indices a) {G H : Mat 3} (hG : G.det ≠ 0)
    (hs : G.transpose = G) (ht : H.transpose = H)
    (hg : ∀ i j, a i + a j ≠ 0 → G i j = 0) (hh : ∀ i j, a i + a j ≠ 0 → H i j = 0) :
    ∃ (d : Fin 3 → ℂ) (α : ℂ), H = G * diagonal d ∧ ∀ k ≠ J.j, d k = α := by
  have hi : Function.Injective a := by
    intro i k e
    rcases J.cases i with rfl|rfl|rfl <;> rcases J.cases k with rfl|rfl|rfl <;>
      simp [J.hi, J.hj, J.hk] at e ⊢
  have ratio (l k : Fin 3) (e : a l + a k = 0) (i : Fin 3) :
      H i k = G i k * (H l k / G l k) := by
    have hz (j : Fin 3) (hj : j ≠ l) : a j + a k ≠ 0 := fun h => hj (hi (by omega))
    have hn : G l k ≠ 0 := by
      intro h
      apply hG
      refine det_eq_zero_of_column_eq_zero k fun j => ?_
      by_cases hj : j = l
      · exact hj ▸ h
      exact hg _ _ (hz j hj)
    by_cases h : i = l
    · rw [h, mul_div_cancel₀ _ hn]
    rw [hh _ _ (hz i h), hg _ _ (hz i h), zero_mul]
  let α := H J.i J.k / G J.i J.k
  let d := fun l => if a l = 0 then H J.j J.j / G J.j J.j else α
  refine ⟨d, α, ?_, fun k hk => if_neg (fun h => hk (hi (h.trans J.hj.symm)))⟩
  ext i k
  rw [mul_diagonal]
  rcases J.cases k with rfl|rfl|rfl
  · have e : G J.k J.i = G J.i J.k := congrFun (congrFun hs J.i) J.k
    have f : H J.k J.i = H J.i J.k := congrFun (congrFun ht J.i) J.k
    simpa [d, α, J.hi, e, f] using ratio J.k J.i (by simp [J.hi, J.hk]) i
  · simpa [d, J.hj] using ratio J.j J.j (by simp [J.hj]) i
  simpa [d, α, J.hk] using ratio J.i J.k (by simp [J.hi, J.hk]) i

theorem proportional_form (hB : Polarized 0 a Q B) (hs : Shape a)
    (hn : ∀ v ∈ piece a B 0, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v = 0)
    (hr : ∀ σ : ℂ ≃+* ℂ, K.map σ = K) (hk : K.transpose = K)
    (hh : ∀ i j, a i + a j ≠ 0 → (B.transpose * K * B) i j = 0) :
    ∃ α : ℂ, K = α • Q.map (algebraMap ℚ ℂ) := by
  let P := Q.map (algebraMap ℚ ℂ)
  have hp : P.transpose = P := congrArg (fun A : Square 3 ℚ => A.map (algebraMap ℚ ℂ)) hB.symmetric_three
  have sym (S : Mat 3) (h : S.transpose = S) : (B.transpose * S * B).transpose = B.transpose * S * B := by
    rw [transpose_mul, transpose_mul, transpose_transpose, h, mul_assoc]
  have hP : P.det ≠ 0 := form_det hB
  have hd : (B.transpose * P * B).det ≠ 0 := by
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hB.basis hP) hB.basis
  obtain ⟨J⟩ := exists_indices hB hs
  obtain ⟨d, α, he, hα⟩ := proportions J hd (sym _ hp) (sym _ hk) (fun _ _ h => gram_zero hB h) hh
  have hu : IsUnit B.transpose := (isUnit_iff_isUnit_det _).mpr (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hB.basis)
  simp only [mul_assoc] at he
  have ht := hu.mul_left_cancel he
  have hy : (P⁻¹ * K) * B = B * diagonal d := by
    rw [mul_assoc, ht, ←mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP), one_mul]
  have hf (σ : ℂ ≃+* ℂ) : (P⁻¹ * K).map σ = P⁻¹ * K := by
    have h : P⁻¹.map σ = (P.map σ)⁻¹ := EndHodge.map_inv σ.toRingHom hP
    rw [Matrix.map_mul, hr, h, show P.map σ = P by ext; simp [P]]
  have h := scalar_of_middle hB.basis J.hj hn hf hy hα
  refine ⟨α, ?_⟩
  rw [←one_mul K, ←mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP), mul_assoc, h, mul_smul_comm, mul_one]

end
end ZilberPink.Fuchsian.SpinSquare.Cross

/-! Over a ternary source with no nonzero rational vector of type (0, 0),
a nonzero rational Hodge map to a polarized ternary target is a similitude. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross
open Matrix Coordinates
noncomputable section

variable {Q Q' : Square 3 ℚ} {a b : Fin 3 → ℤ} {B C T : Mat 3}

theorem zero_or_similarity (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C) (hs : Shape a)
    (hn : ∀ v ∈ piece a B 0, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v = 0)
    (hr : ∀ i j, ∃ q : ℚ, (q:ℂ) = T i j) (ht : WeightZeroMap T a B b C) :
    T = 0 ∨ ∃ R : RationalChange 3, R.l = T ∧ Similarity Q Q' R := by
  let P := Q'.map (algebraMap ℚ ℂ)
  let K := T.transpose * P * T
  have hf (σ : ℂ ≃+* ℂ) : T.map σ = T := by
    ext i j
    obtain ⟨q, hq⟩ := hr i j
    simp [←hq]
  have hK (σ : ℂ ≃+* ℂ) : K.map σ = K := by
    simp only [K, Matrix.map_mul, transpose_map, hf, show P.map σ = P by ext; simp [P]]
  have hp : P.transpose = P := congrArg (fun A : Square 3 ℚ => A.map (algebraMap ℚ ℂ)) hC.symmetric_three
  have hk : K.transpose = K := by simp only [K, transpose_mul, transpose_transpose, hp, mul_assoc]
  have hu (i) : T.mulVec (B.col i) ∈ piece b C (a i) :=
    ht.maps_piece hB.basis hC.basis _ (column_in_piece a B i)
  have he (i j) (h : a i + a j ≠ 0) : (B.transpose * K * B) i j = 0 := by
    have hh := hC.orthogonal _ _ _ _ (hu i) (hu j) h
    rw [pairing_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec, ←dotProduct_mulVec, mulVec_mulVec] at hh
    rw [mul_assoc]
    exact hh
  obtain ⟨α, hα⟩ := proportional_form hB hs hn hK hk he
  have hpair (u v) : pairing Q' (T.mulVec u) (T.mulVec v) = α * pairing Q u v := by
    rw [pairing_eq_dotProduct, pairing_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec,
      ←dotProduct_mulVec, mulVec_mulVec, show T.transpose * Q'.map (algebraMap ℚ ℂ) * T = _ from hα,
      smul_mulVec, dotProduct_smul, smul_eq_mul]
  by_cases ha : α = 0
  · left
    have ht' : T.map (starRingEnd ℂ) = T := by
      ext i j
      obtain ⟨q, hq⟩ := hr i j
      simp [←hq]
    have hv (v : Vec 3) : star (T.mulVec v) = T.mulVec (star v) := by
      funext i
      simpa only [ht'] using (starRingEnd ℂ).map_mulVec T v i
    have hz (i) : T.mulVec (B.col i) = 0 := by
      by_contra h
      have hh := hC.positive _ _ (hu i) h
      rw [hv, hpair, ha, zero_mul, mul_zero, Complex.zero_re] at hh
      exact lt_irrefl _ hh
    have hm : T * B = 0 := Matrix.ext fun i j => congrFun (hz j) i
    rw [←mul_one T, ←mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.basis), ←mul_assoc, hm, zero_mul]
  right
  have hd : T.det ≠ 0 := by
    intro hd
    have h := congrArg det hα
    rw [show K = _ from rfl, det_mul, hd, mul_zero, det_smul] at h
    exact mul_ne_zero (pow_ne_zero _ ha) (form_det hB) h.symm
  obtain ⟨R, rfl⟩ := RankZeroTorus.rationalChange_of_fixed hd hf
  exact ⟨R, rfl, α, ha, hpair⟩

end
end ZilberPink.Fuchsian.SpinSquare.Cross
