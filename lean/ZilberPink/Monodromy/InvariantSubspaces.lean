import ZilberPink.Monodromy.ExtremalMatrices
import ZilberPink.MLFiniteIndex

/-!
# Finiteness criteria from invariant subspaces in rank four

## The direct sum of two rank-two variations

The monodromy Lie algebra is contained in two trace-zero blocks.
Small dimension gives the spread bound. At dimension six the two
blocks are full, providing independent commuting rational elements
with square zero. No assumption on unipotent loops is needed.
-/

namespace ZilberPink.Coordinates
open Matrix Module HodgeSum Transvection Fuchsian.SpinSquare.Permuted
noncomputable section

namespace Transvection

private def upperUnit : Mat 2 := !![0, 1; 0, 0]

private theorem upper_ne : upperUnit ≠ 0 := by
  intro h
  have := congrArg (fun X : Mat 2 => X 0 1) h
  simp [upperUnit] at this

private theorem upper_sandwich (X : Mat 2) : upperUnit * X * upperUnit = X 1 0 • upperUnit := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperUnit, mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

private theorem upper_extremal (b : Bool) :
    ExtremalMatrix (traceBlocks 2 2) (place 2 b upperUnit) := by
  have ht : upperUnit ∈ traceless 2 := by
    change upperUnit.trace = 0
    simp [trace, upperUnit, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases b <;> simp only [place_left, place_right, mem_traceBlocks, ht, Submodule.zero_mem, and_self]
  · intro σ
    have he : upperUnit.map σ.toRingHom = upperUnit := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [upperUnit]
    change (place 2 b upperUnit).map σ.toRingHom = _
    cases b <;> simp only [place_left, place_right, block_map, he, Matrix.map_zero _ (map_zero _)]
  · intro h
    rw [←block_zero (r:=2) (s:=2)] at h
    cases b
    · exact upper_ne (by simpa only [place_right, secondMat_block] using congrArg secondMat h)
    exact upper_ne (by simpa only [place_left, firstMat_block] using congrArg firstMat h)
  · have he : upperUnit * upperUnit = 0 := by
      simpa using upper_sandwich 1
    rw [pow_two, ←place_mul, he, map_zero]
  rintro _ ⟨⟨X,Y⟩, rfl⟩
  change ∃ c : ℂ, place 2 b upperUnit * block X.val Y.val * place 2 b upperUnit = c • place 2 b upperUnit
  cases b
  · exact ⟨Y.val 1 0, by rw [←map_smul, place_right, block_mul, block_mul, zero_mul, zero_mul,
      upper_sandwich, place_right]⟩
  exact ⟨X.val 1 0, by rw [←map_smul, place_left, block_mul, block_mul, zero_mul, zero_mul,
    upper_sandwich, place_left]⟩

private theorem upper_commute : Commute (place 2 true upperUnit) (place 2 false upperUnit) := by
  change place 2 true upperUnit * place 2 false upperUnit = place 2 false upperUnit * place 2 true upperUnit
  simp only [place_left, place_right, block_mul, mul_zero, zero_mul]

private theorem upper_independent (c : ℂ) : c • place 2 true upperUnit ≠ place 2 false upperUnit := by
  intro hc
  rw [← map_smul] at hc
  exact upper_ne (by simpa only [place_left, place_right, secondMat_block] using congrArg secondMat hc.symm)

variable {A : ModelObj} (V : Variation A.M (2+2)) (z : A.X)

/-- Containment of the Lie algebra suffices, even without a given splitting
of the variation. -/
theorem finite_of_two_blocks (h : (V.monodromyLie z).toSubmodule ≤ traceBlocks 2 2) : V.FiniteOptima :=
  finite_in_submodule (traceBlocks 2 2) finrank_traceBlocks.le h
    (upper_extremal true) (upper_extremal false) upper_commute upper_independent

theorem ExtremalMatrix.conjugate {r : ℕ} {L : Submodule ℂ (Mat r)} {N : Mat r}
    (h : ExtremalMatrix L N) (e : RationalChange r) :
    ExtremalMatrix (L.map (Coordinates.sandwich e.l e.v)) (e.act N) := by
  let f := Coordinates.sandwich e.l e.v
  refine ⟨⟨N,h.mem,rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro σ
    simp only [RationalChange.act, Matrix.map_mul, e.map_l_aut, h.rat σ,
      show e.v.map σ = e.v from e.reverse.map_l_aut σ]
  · intro hn
    exact h.nonzero (by rw [← e.reverse_act N, hn, RationalChange.act, mul_zero, zero_mul])
  · rw [pow_two, ← e.act_mul, ← pow_two, h.square]
    exact f.map_zero
  rintro _ ⟨X,hX,rfl⟩
  obtain ⟨c,hc⟩ := h.sandwich X hX
  refine ⟨c,?_⟩
  change e.act N * e.act X * e.act N = _
  rw [← e.act_mul, ← e.act_mul, hc]
  exact f.map_smul c N

/-- A finite-index subgroup may preserve two rational planes. No
determinant restriction on its two blocks is needed. -/
theorem finite_of_virtual_blocks (e : RationalChange (2+2)) (Δ : Subgroup (RationalChange (2+2)))
    (hi : Δ.relIndex (V.monodromyGroup z) ≠ 0)
    (hb : ∀ g ∈ Δ, ∃ X Y : Mat 2, g.l = e.act (block X Y)) : V.FiniteOptima := by
  let f := Coordinates.sandwich e.l e.v
  let L := (traceBlocks 2 2).map f
  have hl : lie (V.algebraicMonodromy z) ⊆ (blocks 2 2).range.map f := by
    have hh : matrixClosure Δ ⊆ (blocks 2 2).range.map f := by
      intro X hX
      refine Submodule.span_le.mpr ?_ (MatrixWords.affine_mem_span hX.2)
      rintro _ ⟨g,hg,rfl⟩
      obtain ⟨P,Q,he⟩ := hb g hg
      exact ⟨block P Q, ⟨(P,Q), rfl⟩, he.symm⟩
    exact (lie_matrixClosure_subset (rational_matrixClosure Δ) hi
      (fun g hg => mem_matrixClosure Δ hg.1)).trans (lie_subset_submodule hh)
  have h : (V.monodromyLie z).toSubmodule ≤ L := by
    change lieSpace (V.rational_algebraicMonodromy z) ≤ L
    rw [← (V.monodromy_ideal A.smooth z).2.2]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨X,hX,Y,hY,rfl⟩
    obtain ⟨_,⟨⟨P,Q⟩,rfl⟩,rfl⟩ := hl hX
    obtain ⟨_,⟨⟨R,S⟩,rfl⟩,rfl⟩ := hl hY
    refine ⟨block P Q * block R S - block R S * block P Q, ?_, ?_⟩
    · rw [block_mul, block_mul, block_sub]
      exact mem_traceBlocks.mpr ⟨bracket_traceless _ _,bracket_traceless _ _⟩
    rw [map_sub]
    exact congrArg₂ (· - ·) (e.act_mul ..) (e.act_mul ..)
  have hd : finrank ℂ L ≤ 6 := (Submodule.finrank_map_le ..).trans_eq finrank_traceBlocks
  refine finite_in_submodule L hd h ((upper_extremal true).conjugate e) ((upper_extremal false).conjugate e) ?_ ?_
  · change e.act _ * e.act _ = e.act _ * e.act _
    rw [← e.act_mul, ← e.act_mul, upper_commute.eq]
  intro c hc
  have he : e.act (c • place 2 true upperUnit) = e.act (place 2 false upperUnit) :=
    (f.map_smul c _).trans hc
  exact upper_independent c (by simpa only [e.reverse_act] using congrArg e.reverse.act he)

end Transvection

/-- Finiteness over every closed subset for two rank-two variations of
any common weight on the same smooth model. -/
theorem Variation.finiteOptima_two_binary {A : ModelObj}
    (V W : Variation A.M 2) (hw : V.weight = W.weight) : (V.directSum W hw).FiniteOptima := by
  let z := Classical.arbitrary A.X
  exact finite_of_two_blocks (V.directSum W hw) z
    (((V.directSum W hw).monodromy_ideal A.smooth z).1.trans (V.directSum_derived_le W hw z A.smooth))

end
end ZilberPink.Coordinates

/-!
## A monodromy-invariant line in rank four

Perfectness forces the monodromy Lie algebra to annihilate the line.
Infinitesimal isometries then descend, as bilinear forms, to a
complement of the common kernel. For an alternating polarization
the Weil adjoint supplies a second independent vector in that kernel.
-/

namespace ZilberPink.Coordinates
open Matrix Module
open scoped ComplexOrder
noncomputable section

variable {r s : ℕ} {A : ModelObj} (V : Variation A.M r) (z : A.X)

private theorem kills_line {u : Vec r}
    (h : ∀ X ∈ V.monodromyLie z, ∃ c : ℂ, X.mulVec u = c • u) :
    ∀ X ∈ V.monodromyLie z, X.mulVec u = 0 := by
  intro X hX
  have he : X ∈ derivedSpan (V.algebraicMonodromy z) := by
    rw [(V.monodromy_ideal A.smooth z).2.2]
    exact hX
  clear hX
  induction he using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨X, hx, Y, hy, rfl⟩ := hT
    obtain ⟨a, ha⟩ := h X hx
    obtain ⟨b, hb⟩ := h Y hy
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, hb, mulVec_smul, mulVec_smul,
      ha, hb, smul_comm, sub_self]
  | zero => exact zero_mulVec u
  | add _ _ _ _ h₁ h₂ => rw [add_mulVec, h₁, h₂, add_zero]
  | smul _ _ _ h₁ => rw [smul_mulVec, h₁, smul_zero]

private def kernelSpace (L : Submodule ℂ (Mat r)) : Submodule ℂ (Vec r) :=
  ⨅ X : L, X.val.mulVecLin.ker

private theorem mem_kernel {L : Submodule ℂ (Mat r)} {u : Vec r} :
    u ∈ kernelSpace L ↔ ∀ X ∈ L, X.mulVec u = 0 := by
  rw [kernelSpace, Submodule.mem_iInf]
  exact ⟨fun h X hx => h ⟨X, hx⟩, fun h X => h X.val X.property⟩

private def compress (S : Mat r) (E : ComplexEmbedding r s) : Mat r →ₗ[ℂ] Mat s where
  toFun X := E.A.transpose * (S * X) * E.A
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private theorem compress_injective (S : Mat r) (hS : IsUnit S.det) (L : Submodule ℂ (Mat r))
    (hL : ∀ X ∈ L, X.transpose * S = -(S * X))
    (E : ComplexEmbedding r s) (hE : kernelSpace L ⊔ E.space = ⊤) :
    Function.Injective ((compress S E).domRestrict L) := by
  have zero_of_blocks {n : ℕ} (T : Matrix (Fin n) (Fin r) ℂ)
      (hK : ∀ v ∈ kernelSpace L, T.mulVec v = 0) (he : T * E.A = 0) : T = 0 := by
    refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    have hx : x ∈ kernelSpace L ⊔ E.space := by rw [hE]; trivial
    obtain ⟨a, ha, b, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    change T.mulVec (a + E.A.mulVec c) = _
    rw [mulVec_add, hK a ha, mulVec_mulVec, he, zero_mulVec, zero_mulVec, zero_add]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨X, hX⟩ ex
  have hz (v) (hv : v ∈ kernelSpace L) := mem_kernel.mp hv X hX
  have h₁ : E.A.transpose * (S * X) = 0 := zero_of_blocks _ (by
    intro v hv
    rw [← mulVec_mulVec, ← mulVec_mulVec, hz v hv, mulVec_zero, mulVec_zero]) ex
  have h₂ : (S * X).transpose = 0 := by
    refine zero_of_blocks _ ?_ (by
      simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose h₁)
    intro v hv
    rw [← neg_neg (S * X), ← hL X hX, transpose_neg, transpose_mul, transpose_transpose,
      neg_mulVec, ← mulVec_mulVec, hz v hv, mulVec_zero, neg_zero]
  apply Subtype.ext
  change X = 0
  simpa only [transpose_transpose, transpose_zero, ← mul_assoc, nonsing_inv_mul _ hS, one_mul, mul_zero]
    using congrArg (fun Y => S⁻¹ * Y.transpose) h₂

/-- The Weil adjoint produces a fixed vector not orthogonal to a
given nonzero fixed vector, even for a complex invariant line. -/
private theorem dual_fixed (S : Mat r) (hS : IsUnit S.det)
    (hl : ∀ X ∈ V.monodromyLie z, X.transpose * S = -(S * X))
    {u : Vec r} (hu : u ≠ 0) (h : ∀ X ∈ V.monodromyLie z, X.mulVec u = 0) :
    ∃ v, (∀ X ∈ V.monodromyLie z, X.mulVec v = 0) ∧ u ⬝ᵥ S.mulVec v ≠ 0 := by
  let W := weilForm V.weight V.label (V.Q z) (V.H z z)
  let v := S⁻¹.mulVec (star (W.mulVec u))
  have he : S.mulVec v = star (W.mulVec u) := by
    rw [show v = S⁻¹.mulVec _ from rfl, mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec]
  refine ⟨v, ?_, ?_⟩
  · intro X hx
    obtain ⟨T, ht, heq⟩ := V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth A.smooth z) hx
    have hz : X.conjTranspose.mulVec (W.mulVec u) = 0 := by
      rw [mulVec_mulVec, show X.conjTranspose * W = W * T from heq, ← mulVec_mulVec, h T ht, mulVec_zero]
    have h₁ : X.transpose.mulVec (S.mulVec v) = 0 := by
      simpa only [he, mulVec_transpose, star_mulVec, conjTranspose_conjTranspose, star_zero] using
        congrArg star hz
    rw [mulVec_mulVec, hl X hx, neg_mulVec, neg_eq_zero, ← mulVec_mulVec] at h₁
    exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det S).mpr hS) (h₁.trans (mulVec_zero S).symm)
  have hp := (weil_posDef (V.polarized z z (V.covers z))).dotProduct_mulVec_pos hu
  intro h₀
  rw [he] at h₀
  apply hp.ne'
  change star u ⬝ᵥ W.mulVec u = 0
  rw [star_dotProduct, dotProduct_comm, h₀, star_zero]

private theorem symmetric_of_nonnull {u : Vec r}
    (h : u ⬝ᵥ ((V.Q z).map (algebraMap ℚ ℂ)).mulVec u ≠ 0) :
    ((V.Q z).map (algebraMap ℚ ℂ)).transpose = (V.Q z).map (algebraMap ℚ ℂ) := by
  let S := (V.Q z).map (algebraMap ℚ ℂ)
  have hB := V.polarized z z (V.covers z)
  rcases Int.even_or_odd V.weight with hw | hw
  · ext i j
    simp [hB.parity j i, hw.neg_one_zpow]
  have hs : S.transpose = -S := by
    ext i j
    simp [S, hB.parity j i, hw.neg_one_zpow]
  have he : u ⬝ᵥ S.mulVec u = -(u ⬝ᵥ S.mulVec u) := by
    nth_rw 1 [dotProduct_mulVec]
    rw [← mulVec_transpose, hs, neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hz := eq_neg_iff_add_eq_zero.mp he
  rw [← two_mul] at hz
  exact (h ((mul_eq_zero.mp hz).resolve_left two_ne_zero)).elim

/-- An invariant complex line in the original representation suffices. -/
theorem Variation.monodromyDimension_of_invariant_line (V : Variation A.M 4) (z : A.X)
    {u : Vec 4} (hu : u ≠ 0) (h : ∀ X ∈ V.monodromyLie z, ∃ c : ℂ, X.mulVec u = c • u) :
    V.monodromyDimension z ≤ 3 := by
  let L := (V.monodromyLie z).toSubmodule
  let S := (V.Q z).map (algebraMap ℚ ℂ)
  have hS : IsUnit S.det := (V.polarized z z (V.covers z)).form_unit
  have hL (X) (hx : X ∈ L) : X.transpose * S = -(S * X) := by
    have hi : V.algebraicMonodromy z ⊆ formIsometries (V.Q z) := by
      apply matrixClosure_le _ (rational_formIsometries _)
      rintro _ ⟨γ, rfl⟩
      exact ⟨(V.transportChange γ).det_left_ne_zero, (pairing_isometry_iff _ _ _).mp
        (V.transportChange_isometry γ)⟩
    exact lie_formIsometries (lieSpace_mono (V.rational_algebraicMonodromy z)
      (rational_formIsometries _) hi hx)
  let K := kernelSpace L
  have hu' : u ∈ K := mem_kernel.mpr (kills_line V z h)
  have h₀ : (⟨u, hu'⟩ : K) ≠ 0 := fun he => hu (congrArg Subtype.val he)
  have hk : 0 < finrank ℂ K := by
    letI : Nontrivial K := ⟨⟨_, _, h₀⟩⟩
    exact finrank_pos
  obtain ⟨C, hC⟩ := K.exists_isCompl
  obtain ⟨E, he⟩ := ComplexEmbedding.exists_space C
  have hs := Submodule.finrank_sup_add_finrank_inf_eq K C
  rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, finrank_pi, Fintype.card_fin] at hs
  let f := (compress S E).domRestrict L
  have hf : Function.Injective f := compress_injective S hS L hL E (by rw [he]; exact hC.sup_eq_top)
  by_cases hb : finrank ℂ C ≤ 2
  · have he : V.monodromyDimension z ≤ finrank ℂ (Mat (finrank ℂ C)) :=
      LinearMap.finrank_le_finrank_of_injective hf
    simp only [Mat, finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at he
    have := Nat.mul_le_mul hb hb
    have := V.monodromy_dimensions A.smooth z
    omega
  have heq : finrank ℂ C = 3 := by omega
  obtain ⟨v, hv, hn⟩ := dual_fixed V z S hS hL hu (kills_line V z h)
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (by omega : finrank ℂ K = 1) h₀
    (⟨v, mem_kernel.mpr hv⟩ : K)
  have hsym : S.transpose = S := symmetric_of_nonnull V z (u := u) fun hz => by
    apply hn
    have hv' : c • u = v := congrArg Subtype.val hc
    rw [← hv', mulVec_smul, dotProduct_smul, hz, smul_zero]
  have hd : finrank ℂ f.range ≤ Fintype.card (SpinFull.Upper (finrank ℂ C)) := by
    apply SpinFull.finrank_skew 1 (by simp) transpose_one
    rintro _ ⟨⟨X, hx⟩, rfl⟩
    rw [mul_one, one_mul]
    change (E.A.transpose * (S * X) * E.A).transpose = -(E.A.transpose * (S * X) * E.A)
    rw [transpose_mul, transpose_mul, transpose_mul, hsym, hL X hx, transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc E.A.transpose]
  rw [LinearMap.finrank_range_of_inj hf, heq, SpinFull.card_three] at hd
  exact hd

end
end ZilberPink.Coordinates

/-!
## A single invariant rational plane

At finite index the complex representation is completely reducible.
A rational complement is obtained by descending the linear space of
commuting matrices with image in the plane and scalar restriction to it.
-/

namespace ZilberPink.Coordinates.Transvection
open Matrix Set Module HodgeSum
noncomputable section
variable {r : ℕ} {A : ModelObj}

private theorem action_map (σ : ℂ ≃+* ℂ) (X : Mat r) (v : Vec r) :
    (X.map σ).mulVec v = σ ∘ X.mulVec (σ.symm ∘ v) := by
  have he : σ ∘ X.mulVec (σ.symm ∘ v) = (X.map σ).mulVec (σ ∘ (σ.symm ∘ v)) :=
    funext (σ.toRingHom.map_mulVec X (σ.symm ∘ v))
  rw [he, show σ ∘ (σ.symm ∘ v) = v from funext fun i => σ.apply_symm_apply (v i)]

/-- Descent of a complementary invariant subspace works in every rank. -/
theorem rational_complement (V : Variation A.M r) (z : A.X) (Γ : Subgroup (RationalChange r))
    (hΓ : Γ ≤ V.monodromyGroup z) (hi : Γ.relIndex (V.monodromyGroup z) ≠ 0)
    (U : Submodule ℂ (Vec r)) (hu : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U)
    (hs : ∀ g ∈ Γ, MapsTo g.l.mulVec U U) :
    ∃ W : Submodule ℂ (Vec r), IsCompl U W ∧
      (∀ (σ : ℂ ≃+* ℂ) v, v ∈ W → σ ∘ v ∈ W) ∧ ∀ g ∈ Γ, MapsTo g.l.mulVec W W := by
  by_cases hzero : U = ⊥
  · subst U
    exact ⟨⊤, isCompl_bot_top, fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩
  let L : Submodule ℂ (Mat r) :=
    { carrier := {T | (∀ v, T.mulVec v ∈ U) ∧ (∀ g ∈ Γ, Commute g.l T) ∧
        ∃ c : ℂ, ∀ v ∈ U, T.mulVec v = c • v}
      zero_mem' := ⟨by simp, fun _ _ => Commute.zero_right _, 0, by simp⟩
      add_mem' := by
        rintro X Y ⟨hx,hx',c,hc⟩ ⟨hy,hy',d,hd⟩
        exact ⟨fun v => by rw [add_mulVec]; exact U.add_mem (hx v) (hy v),
          fun g hg => (hx' g hg).add_right (hy' g hg), c+d, fun v hv => by
            rw [add_mulVec,hc v hv,hd v hv,add_smul]⟩
      smul_mem' := by
        rintro a X ⟨hx,hx',c,hc⟩
        exact ⟨fun v => by rw [smul_mulVec]; exact U.smul_mem a (hx v),
          fun g hg => (hx' g hg).smul_right a, a*c, fun v hv => by rw [smul_mulVec,hc v hv,smul_smul]⟩ }
  have hL (σ : ℂ ≃+* ℂ) (T : Mat r) (ht : T ∈ L) : T.map σ ∈ L := by
    obtain ⟨hr,hg,c,hc⟩ := ht
    refine ⟨fun v => by rw [action_map]; exact hu σ _ (hr _), ?_, σ c, ?_⟩
    · intro g hg'
      change g.l * T.map σ = T.map σ * g.l
      rw [←g.map_l_aut σ,←Matrix.map_mul,←Matrix.map_mul,(hg g hg').eq]
    intro v hv
    rw [action_map,hc _ (hu σ.symm v hv)]
    ext i
    simp
  obtain ⟨W,h,hW⟩ := V.monodromy_complement_of_finite_index A.smooth hΓ hi U hs
  let P := LinearMap.toMatrix' (U.projection W h)
  have hl (v) (hv : v ∈ U) : P.mulVec v = v :=
    (LinearMap.toMatrix'_mulVec _ _).trans (Submodule.projection_apply_left h ⟨v,hv⟩)
  have hr (v) (hv : v ∈ W) : P.mulVec v = 0 :=
    (LinearMap.toMatrix'_mulVec _ _).trans ((Submodule.projection_apply_eq_zero_iff h).mpr hv)
  have hP : P ∈ L := by
    refine ⟨?_, ?_, 1, fun v hv => (hl v hv).trans (one_smul _ _).symm⟩
    · intro v
      rw [show P.mulVec v = _ from LinearMap.toMatrix'_mulVec _ _]
      exact Submodule.projection_apply_mem h v
    intro g hg
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ W by rw [h.sup_eq_top]; trivial)
    simp only [←mulVec_mulVec,mulVec_add,hl _ hx,hr _ hy,add_zero,
      hl _ (hs g hg hx),hr _ (hW g hg hy),mulVec_zero]
  obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hzero
  have he : ∃ T ∈ L, FixedSpan.Fixed T ∧ T.mulVec v ≠ 0 := by
    by_contra! hn
    have hh : ∀ T ∈ L, T.mulVec v = 0 := by
      rw [← FixedSpan.span_fixed L hL]
      intro T hT
      induction hT using Submodule.span_induction with
      | mem _ ht => exact hn _ ht.1 ht.2
      | zero => exact zero_mulVec v
      | add _ _ _ _ hx hy => rw [add_mulVec,hx,hy,add_zero]
      | smul _ _ _ hx => rw [smul_mulVec,hx,smul_zero]
    exact hv' ((hl _ hv).symm.trans (hh _ hP))
  obtain ⟨T,⟨ht,hg,c,hc⟩,hf,hvT⟩ := he
  have hn : c ≠ 0 := fun hz => hvT (by rw [hc _ hv,hz,zero_smul])
  refine ⟨T.mulVecLin.ker, ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩, ?_, ?_⟩
  · intro x hx hx'
    exact (smul_eq_zero.mp ((hc x hx).symm.trans hx')).resolve_left hn
  · refine top_unique fun x _ => ?_
    let y := c⁻¹ • T.mulVec x
    have hy := U.smul_mem c⁻¹ (ht x)
    refine Submodule.mem_sup.mpr ⟨y,hy,x-y,?_,by abel⟩
    change T.mulVec (x-y) = 0
    rw [mulVec_sub,hc _ hy,smul_inv_smul₀ hn,sub_self]
  · intro σ x hx
    change T.mulVec (σ ∘ x) = 0
    rw [←hf σ,action_map,show σ.symm ∘ (σ ∘ x) = x from funext fun i => σ.symm_apply_apply (x i),
      show T.mulVec x = 0 from hx]
    exact funext fun _ => σ.map_zero
  intro g hg' x hx
  change T.mulVec (g.l.mulVec x) = 0
  rw [mulVec_mulVec,←(hg g hg').eq,←mulVec_mulVec,show T.mulVec x = 0 from hx,mulVec_zero]

private theorem plane_frame {U W : Submodule ℂ (Vec (2+2))}
    (hu : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U)
    (hw : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ W → σ ∘ v ∈ W)
    (h : IsCompl U W) (hd : finrank ℂ U = 2) :
    ∃ e : RationalChange (2+2), ∀ X : Mat (2+2), MapsTo X.mulVec U U → MapsTo X.mulVec W W →
      ∃ T S : Mat 2, X = e.act (block T S) := by
  have hr : finrank ℂ W = 2 := by
    have hm := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [h.sup_eq_top, h.inf_eq_bot, finrank_top, finrank_bot, finrank_pi, Fintype.card_fin, hd] at hm
    omega
  let a : Vec 2 ≃ₗ[ℂ] U := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, hd])
  let b : Vec 2 ≃ₗ[ℂ] W := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_pi, Fintype.card_fin, hr])
  let l : Vec (2+2) →ₗ[ℂ] Vec 2 := { toFun := left, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let r : Vec (2+2) →ₗ[ℂ] Vec 2 := { toFun := right, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let F := LinearMap.toMatrix' ((U.subtype.comp (a.toLinearMap.comp l)) + (W.subtype.comp (b.toLinearMap.comp r)))
  have hf v : F.mulVec v = (a (left v)).val + (b (right v)).val := LinearMap.toMatrix'_mulVec _ _
  have hF : F.det ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det F).mp (Matrix.mulVec_surjective_iff_isUnit.mp ?_)).ne_zero
    intro v
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ W by rw [h.sup_eq_top]; trivial)
    exact ⟨Fin.append (a.symm ⟨x,hx⟩) (b.symm ⟨y,hy⟩), by simp [hf]⟩
  let L : Submodule ℂ (Mat (2+2)) :=
    { carrier := {T | (∀ v, right v = 0 → T.mulVec v ∈ U) ∧ (∀ v, left v = 0 → T.mulVec v ∈ W)}
      zero_mem' := by simp
      add_mem' := fun hx hy => ⟨fun v hv => by rw [add_mulVec]; exact U.add_mem (hx.1 v hv) (hy.1 v hv),
        fun v hv => by rw [add_mulVec]; exact W.add_mem (hx.2 v hv) (hy.2 v hv)⟩
      smul_mem' := fun c _ hx => ⟨fun v hv => by rw [smul_mulVec]; exact U.smul_mem c (hx.1 v hv),
        fun v hv => by rw [smul_mulVec]; exact W.smul_mem c (hx.2 v hv)⟩ }
  have hL (σ : ℂ ≃+* ℂ) T (ht : T ∈ L) : T.map σ ∈ L := by
    constructor
    · intro v hv
      rw [action_map]
      apply hu σ _ (ht.1 _ ?_)
      change σ.symm ∘ right v = 0
      rw [hv]
      exact funext fun _ => σ.symm.map_zero
    intro v hv
    rw [action_map]
    apply hw σ _ (ht.2 _ ?_)
    change σ.symm ∘ left v = 0
    rw [hv]
    exact funext fun _ => σ.symm.map_zero
  have hm : F ∈ L := ⟨fun v hv => by simp [hf, hv], fun v hv => by simp [hf, hv]⟩
  obtain ⟨e,he⟩ := exists_rationalChange_of_submodule L hL hm hF
  have hin (v : Vec (2+2)) : (e.l.mulVec v ∈ U → right v = 0) ∧ (e.l.mulVec v ∈ W → left v = 0) := by
    let x := Fin.append (left v) (0 : Vec 2)
    let y := Fin.append (0 : Vec 2) (right v)
    have hxy : v = x+y := by
      apply ext_vec
      · change left v = left x + left y
        simp [x,y]
      change right v = right x + right y
      simp [x,y]
    have hx := he.1 x (right_append ..)
    have hy := he.2 y (left_append ..)
    have hz (w : Vec (2+2)) (hh : e.l.mulVec w = 0) : w = 0 := by
      rw [← one_mulVec w, ← e.vl, ← mulVec_mulVec, hh, mulVec_zero]
    constructor
    · intro hv
      rw [hxy, mulVec_add] at hv
      have hh := hz y (Submodule.disjoint_def.mp h.disjoint _ ((U.add_mem_iff_right hx).mp hv) hy)
      exact (right_append ..).symm.trans (congrArg right hh)
    intro hv
    rw [hxy, mulVec_add] at hv
    have hh := hz x (Submodule.disjoint_def.mp h.disjoint _ hx ((W.add_mem_iff_left hy).mp hv))
    exact (left_append ..).symm.trans (congrArg left hh)
  refine ⟨e, fun X hX hY => ?_⟩
  let T := e.reverse.act X
  have ht v : e.l.mulVec (T.mulVec v) = X.mulVec (e.l.mulVec v) := by
    change e.l.mulVec ((e.v * X * e.l).mulVec v) = _
    rw [mulVec_mulVec, ←mul_assoc, ←mul_assoc, e.lv, one_mul, mulVec_mulVec]
  have hb : block (firstMat T) (secondMat T) = T := by
    apply block_of_zero
    · intro i j
      let v : Vec (2+2) := Pi.single (Fin.natAdd 2 j) 1
      have hv : left v = 0 := by ext k; fin_cases k <;> fin_cases j <;> simp [left, v]
      have hh := (hin (T.mulVec v)).2 (ht v ▸ hY (he.2 v hv))
      simpa only [v, mulVec_single_one, left, Function.comp_apply, col_apply, Pi.zero_apply] using congrFun hh i
    intro i j
    let v : Vec (2+2) := Pi.single (Fin.castAdd 2 j) 1
    have hv : right v = 0 := by ext k; fin_cases k <;> fin_cases j <;> simp [right, v]
    have hh := (hin (T.mulVec v)).1 (ht v ▸ hX (he.1 v hv))
    simpa only [v, mulVec_single_one, right, Function.comp_apply, col_apply, Pi.zero_apply] using congrFun hh i
  exact ⟨_, _, (e.act_reverse X).symm.trans (congrArg e.act hb.symm)⟩

/-- A two-dimensional rational invariant plane at finite index suffices. -/
theorem finite_of_invariant_plane (V : Variation A.M 4) (z : A.X) (Γ : Subgroup (RationalChange 4))
    (hΓ : Γ ≤ V.monodromyGroup z) (hi : Γ.relIndex (V.monodromyGroup z) ≠ 0)
    (U : Submodule ℂ (Vec 4)) (hu : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U)
    (hs : ∀ g ∈ Γ, MapsTo g.l.mulVec U U) (hd : finrank ℂ U = 2) : V.FiniteOptima := by
  obtain ⟨W,h,hw,ht⟩ := rational_complement V z Γ hΓ hi U hu hs
  obtain ⟨e,he⟩ := plane_frame hu hw h hd
  exact finite_of_virtual_blocks V z e Γ hi (fun g hg => he g.l (hs g hg) (ht g hg))

end
end ZilberPink.Coordinates.Transvection
