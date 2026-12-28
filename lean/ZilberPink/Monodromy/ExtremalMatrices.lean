import ZilberPink.Monodromy.SmallOptima

/-!
# Commuting rational matrices and split orthogonal forms

## A matrix criterion for finiteness in small monodromy dimension

For a square-zero matrix `N`, the double commutator with `X` is
`-2 N X N`. It suffices to test these products inside the monodromy
Lie algebra. The adjoint for the Hodge metric gives a nonzero product.
-/

namespace ZilberPink.Coordinates.Transvection
open Matrix Set Fuchsian.SpinSquare.Permuted
open scoped ComplexOrder
noncomputable section
variable {r : ℕ}

/-- A rational square-zero element whose double commutators on `L`
belong to its own line. -/
structure ExtremalMatrix (L : Submodule ℂ (Mat r)) (N : Mat r) : Prop where
  mem : N ∈ L
  rat : RatMat N
  nonzero : N ≠ 0
  square : N^2 = 0
  sandwich : ∀ X ∈ L, ∃ c : ℂ, N * X * N = c • N

variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {N M : Mat r}

theorem extremal_coordinates (D : V.MonodromySplit A.smooth z)
    (h : ExtremalMatrix (V.monodromyLie z).toSubmodule N) :
    ∃ u : Vec D.s, D.E.asMatrix ℂ u = N ∧ RationalExtremal D u := by
  have hn : N ∈ V.monodromyLie z := h.mem
  obtain ⟨u, hu⟩ : N ∈ D.movingLie ℂ := D.movingLie_complex.symm ▸ hn
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · rintro rfl
    exact h.nonzero (hu.symm.trans (map_zero _))
  · intro σ
    apply (D.E.left_asMatrix ℂ).injective
    have he := funext (σ.toRingHom.map_mulVec D.E.A u)
    change σ ∘ (D.E.A.mulVec u) = (D.E.A.map σ).mulVec (σ ∘ u) at he
    rw [D.E.rational_A] at he
    have hr : RatMat (D.E.asMatrix ℂ u) := hu.symm ▸ h.rat
    exact (congrArg EndHodge.unpack he.symm).trans (hr σ)
  let T := (D.E.adjointMap ℂ u)^2
  have hd (v : Vec D.s) : D.E.asMatrix ℂ (T.mulVec v) = (-2 : ℂ) • (N * D.E.asMatrix ℂ v * N) := by
    unfold T
    rw [pow_two, ← mulVec_mulVec, D.E.adjoint_mulVec, D.E.adjoint_mulVec,
      D.moving_br_matrix, D.moving_br_matrix, hu]
    have hs : N * N = 0 := (pow_two N).symm.trans h.square
    rw [mul_sub, sub_mul, ← mul_assoc N N, hs, zero_mul, mul_assoc _ N N, hs, mul_zero,
      neg_smul, two_smul, ← mul_assoc]
    abel
  have he (v : Vec D.s) : ∃ c : ℂ, c • u = T.mulVec v := by
    have hv : D.E.asMatrix ℂ v ∈ V.monodromyLie z := by
      rw [← D.movingLie_complex]
      exact ⟨v, rfl⟩
    obtain ⟨c, hc⟩ := h.sandwich _ hv
    refine ⟨-2*c, (D.E.left_asMatrix ℂ).injective ?_⟩
    rw [map_smul, hu, hd, hc, smul_smul]
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · rintro _ ⟨v, rfl⟩
    exact Submodule.mem_span_singleton.mpr (he v)
  obtain ⟨Y, hY, ha⟩ := V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth A.smooth z) hn
  obtain ⟨v, hv⟩ : Y ∈ D.movingLie ℂ := D.movingLie_complex.symm ▸ (show Y ∈ V.monodromyLie z from hY)
  have hp := sandwich_ne_zero (weil_posDef (V.polarized z z (V.covers z))) ha h.nonzero
  obtain ⟨c, hc⟩ := he v
  have hc' : c ≠ 0 := by
    intro ez
    have hz := hd v
    rw [← hc, ez, zero_smul, map_zero, hv] at hz
    exact smul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hp hz.symm
  exact ⟨c⁻¹ • v, by change T.mulVec _ = _; rw [mulVec_smul, ← hc, inv_smul_smul₀ hc']⟩

/-- Two commuting independent elements suffice without restrictions on
their matrix ranks or on the generators of the monodromy group. -/
theorem finite_of_matrix_pair (hd : V.monodromyDimension z ≤ 7)
    (hN : ExtremalMatrix (V.monodromyLie z).toSubmodule N)
    (hM : ExtremalMatrix (V.monodromyLie z).toSubmodule M)
    (hc : Commute N M) (hi : ∀ c : ℂ, c • N ≠ M) : V.FiniteOptima := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨u, hu, hu'⟩ := extremal_coordinates D hN
  obtain ⟨v, hv, hv'⟩ := extremal_coordinates D hM
  refine finite_of_extremal_pair hd hu' hv' ?_ ?_
  · apply (D.E.left_asMatrix ℂ).injective
    rw [D.moving_br_matrix, hu, hv, map_zero, hc.eq, sub_self]
  intro c h
  exact hi c (by rw [← hu, ← hv, ← map_smul, h])

/-- In dimension at most six one can test the matrices in an ambient
submodule. Either the monodromy Lie algebra fills that submodule or
its dimension is at most three. -/
theorem finite_in_submodule (L : Submodule ℂ (Mat r)) (hL : Module.finrank ℂ L ≤ 6)
    (h : (V.monodromyLie z).toSubmodule ≤ L) {N M : Mat r}
    (hN : ExtremalMatrix L N) (hM : ExtremalMatrix L M)
    (hc : Commute N M) (hi : ∀ c : ℂ, c • N ≠ M) : V.FiniteOptima := by
  have hd : V.monodromyDimension z ≤ 6 := (Submodule.finrank_mono h).trans hL
  rcases V.monodromy_dimensions A.smooth z with h₃ | h₆ | h₈
  · exact V.finiteOptima_of_orbitSpread (V.spread_of_small_monodromy A.smooth z h₃)
  · have he := Submodule.eq_of_le_of_finrank_le h (hL.trans h₆.ge)
    subst L
    exact finite_of_matrix_pair (A := A) (hd.trans (by decide)) hN hM hc hi
  omega

end
end ZilberPink.Coordinates.Transvection

/-!
## Commuting infinitesimal isometries from a rational null plane

Complete one vector of the plane to a hyperbolic pair perpendicular
to the other vector. Wedging each member of the pair with this
common null vector gives two independent square-zero operators.
-/

namespace ZilberPink.Coordinates
open Matrix Fuchsian.SpinSquare.Permuted
noncomputable section
variable {r : ℕ}

/-- A two-dimensional totally isotropic plane for a symmetric rational form. -/
def NullPlane (Q : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∃ u v : Fin r → ℚ, u ≠ 0 ∧ (∀ c : ℚ, c • u ≠ v) ∧
    u ⬝ᵥ Q.mulVec u = 0 ∧ u ⬝ᵥ Q.mulVec v = 0 ∧ v ⬝ᵥ Q.mulVec v = 0

namespace NullPlane
variable {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem symm {F : Type*} [Field F] {S : Matrix (Fin r) (Fin r) F}
    (hs : S.transpose = S) (x y : Fin r → F) : x ⬝ᵥ S.mulVec y = y ⬝ᵥ S.mulVec x := by
  rw [dotProduct_mulVec, ← hs, vecMul_transpose, dotProduct_comm, hs]

private theorem dual (hn : Q.det ≠ 0) {u : Fin r → ℚ} (hu : u ≠ 0) :
    ∃ v, u ⬝ᵥ Q.mulVec v = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  refine ⟨Q⁻¹.mulVec (Pi.single i (u i)⁻¹), ?_⟩
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), one_mulVec,
    dotProduct_single, mul_inv_cancel₀ hi]

/-- Complete the second null vector to a hyperbolic pair in the
orthogonal complement of the first. -/
theorem partner (hs : Q.transpose = Q) (hn : Q.det ≠ 0) {u v : Fin r → ℚ}
    (hu : u ≠ 0) (hi : ∀ c : ℚ, c • u ≠ v) (huv : u ⬝ᵥ Q.mulVec v = 0)
    (hvv : v ⬝ᵥ Q.mulVec v = 0) :
    ∃ w, u ⬝ᵥ Q.mulVec w = 0 ∧ v ⬝ᵥ Q.mulVec w = 1 ∧ w ⬝ᵥ Q.mulVec w = 0 := by
  obtain ⟨x, hx⟩ := dual hn hu
  obtain ⟨y, hy⟩ := dual hn (sub_ne_zero.mpr (hi (v ⬝ᵥ Q.mulVec x)).symm)
  let z := y - (u ⬝ᵥ Q.mulVec y) • x
  have huz : u ⬝ᵥ Q.mulVec z = 0 := by simp [z, mulVec_sub, mulVec_smul, hx]
  have hvz : v ⬝ᵥ Q.mulVec z = 1 := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul] at hy
    unfold z
    rwa [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, mul_comm]
  refine ⟨z - (z ⬝ᵥ Q.mulVec z / 2) • v, ?_, ?_, ?_⟩
  · simp [mulVec_sub, mulVec_smul, huz, huv]
  · simp [mulVec_sub, mulVec_smul, hvz, hvv]
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, symm hs z v, hvz, hvv]
  ring

/-- The infinitesimal isometries of the form. -/
def skew (S : Mat r) : Submodule ℂ (Mat r) where
  carrier := {X | X.transpose * S = -(S * X)}
  zero_mem' := by simp
  add_mem' {X Y} h k := by
    change (X + Y).transpose * S = -(S * (X + Y))
    rw [transpose_add, add_mul, mul_add, h, k, neg_add]
  smul_mem' t X h := by
    change (t • X).transpose * S = -(S * (t • X))
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, h, smul_neg]

private def operator (S : Mat r) (u v : Vec r) := (vecMulVec u v - vecMulVec v u) * S

private theorem apply_op (S : Mat r) (u v x : Vec r) :
    (operator S u v).mulVec x = (v ⬝ᵥ S.mulVec x) • u - (u ⬝ᵥ S.mulVec x) • v := by
  rw [operator, ← mulVec_mulVec, sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec]
  ext i
  simp [smul_eq_mul, mul_comm]

private theorem sandwich {S : Mat r} (hs : S.transpose = S) (u v : Vec r)
    {X : Mat r} (hX : X ∈ skew S) :
    operator S u v * X * operator S u v = (v ⬝ᵥ S.mulVec (X.mulVec u)) • operator S u v := by
  have hT : (S * X).transpose = -(S * X) := by
    rw [transpose_mul, hs]
    exact hX
  have ha (a b : Vec r) : a ⬝ᵥ S.mulVec (X.mulVec b) = -(b ⬝ᵥ S.mulVec (X.mulVec a)) := by
    rw [mulVec_mulVec, mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec,
      neg_dotProduct, dotProduct_comm]
  have hz (a : Vec r) : a ⬝ᵥ S.mulVec (X.mulVec a) = 0 := by
    have h := eq_neg_iff_add_eq_zero.mp (ha a a)
    rw [← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  rw [smul_mulVec, ← mulVec_mulVec, apply_op S u v x, mulVec_sub, mulVec_smul, mulVec_smul,
    ← mulVec_mulVec, ← mulVec_mulVec, apply_op, apply_op, hz, hz, ha u v]
  module

local notation "ι" => algebraMap ℚ ℂ

private theorem map_pair (u v : Fin r → ℚ) :
    (ι ∘ u) ⬝ᵥ (Q.map ι).mulVec (ι ∘ v) = ι (u ⬝ᵥ Q.mulVec v) := by
  rw [RingHom.map_dotProduct]
  exact congrArg _ (funext ((ι).map_mulVec Q v)).symm

private theorem rational (u v : Fin r → ℚ) : RatMat (operator (Q.map ι) (ι ∘ u) (ι ∘ v)) := by
  intro σ
  ext i j
  simp [operator, Matrix.mul_apply, vecMulVec_apply]

private theorem extremal {S : Mat r} (hs : S.transpose = S) {u v : Vec r}
    (hr : RatMat (operator S u v)) (hn : operator S u v ≠ 0)
    (hu : (operator S u v).mulVec u = 0) (hv : (operator S u v).mulVec v = 0) :
    Transvection.ExtremalMatrix (skew S) (operator S u v) := by
  refine ⟨?_, hr, hn, ?_, fun _ hX => ⟨_, sandwich hs u v hX⟩⟩
  · change (operator S u v).transpose * S = -(S * operator S u v)
    rw [operator, transpose_mul, hs, transpose_sub, transpose_vecMulVec, transpose_vecMulVec,
      ← neg_sub (vecMulVec u v), mul_neg, neg_mul, mul_assoc]
  refine Matrix.ext_iff_mulVec.mpr fun x => ?_
  simp only [pow_two, ← mulVec_mulVec, apply_op S u v x, mulVec_sub, mulVec_smul, hu, hv,
    smul_zero, sub_self, zero_mulVec]

/-- Every rational null plane supplies an independent commuting pair
whose double brackets with infinitesimal isometries lie on their respective lines. -/
theorem operators (h : NullPlane Q) (hs : Q.transpose = Q) (hn : Q.det ≠ 0) :
    ∃ N M : Mat r, Transvection.ExtremalMatrix (skew (Q.map ι)) N ∧
      Transvection.ExtremalMatrix (skew (Q.map ι)) M ∧ Commute N M ∧ ∀ c : ℂ, c • N ≠ M := by
  obtain ⟨u, v, hu, hi, huu, huv, hvv⟩ := h
  obtain ⟨w, huw, hvw, hww⟩ := partner hs hn hu hi huv hvv
  let S := Q.map ι
  have hS : S.transpose = S := congrArg (fun A => A.map ι) hs
  have hne : ι ∘ u ≠ 0 := fun he =>
    hu (funext fun i => (ι).injective (by simpa using congrFun he i))
  let N := operator S (ι ∘ u) (ι ∘ v)
  let M := operator S (ι ∘ u) (ι ∘ w)
  have hNu : N.mulVec (ι ∘ u) = 0 := by simp [N, S, apply_op, map_pair, symm hs v u, huu, huv]
  have hNv : N.mulVec (ι ∘ v) = 0 := by simp [N, S, apply_op, map_pair, huv, hvv]
  have hNw : N.mulVec (ι ∘ w) = ι ∘ u := by simp [N, S, apply_op, map_pair, huw, hvw]
  have hMu : M.mulVec (ι ∘ u) = 0 := by simp [M, S, apply_op, map_pair, symm hs w u, huu, huw]
  have hMv : M.mulVec (ι ∘ v) = ι ∘ u := by simp [M, S, apply_op, map_pair, symm hs w v, huv, hvw]
  have hMw : M.mulVec (ι ∘ w) = 0 := by simp [M, S, apply_op, map_pair, huw, hww]
  have hN : N ≠ 0 := by
    intro he
    rw [he, zero_mulVec] at hNw
    exact hne hNw.symm
  have hM : M ≠ 0 := by
    intro he
    rw [he, zero_mulVec] at hMv
    exact hne hMv.symm
  refine ⟨N, M, extremal hS (rational u v) hN hNu hNv,
    extremal hS (rational u w) hM hMu hMw, ?_, ?_⟩
  · refine Matrix.ext_iff_mulVec.mpr fun x => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, show M.mulVec x = _ from apply_op S _ _ x,
      show N.mulVec x = _ from apply_op S _ _ x]
    simp only [mulVec_sub, mulVec_smul, hNu, hMu, hNw, hMv, smul_zero]
  intro c he
  rw [← he, smul_mulVec, hNv, smul_zero] at hMv
  exact hne hMv.symm

end NullPlane
end
end ZilberPink.Coordinates

/-!
## Rank four with a split orthogonal form

A rational totally isotropic plane for the symmetric polarization
suffices for finiteness. More generally the split form can be any
nondegenerate symmetric form preserved up to finite index.
The conclusion for period images uses the same level for both
clauses of atypicality.
-/

namespace ZilberPink.Coordinates
open Matrix Module Set
noncomputable section

variable {A : ModelObj} (V : Variation A.M 4) (z : A.X)

private theorem card_four : Fintype.card (SpinFull.Upper 4) = 6 := by decide

/-- The form need not be the polarization. The intersection of
`Δ` with monodromy has finite index in monodromy. -/
theorem Variation.finiteOptima_of_split_form {Q : Matrix (Fin 4) (Fin 4) ℚ}
    (hs : Q.transpose = Q) (hn : Q.det ≠ 0) (hQ : NullPlane Q)
    (Δ : Subgroup (RationalChange 4)) (hf : Δ.relIndex (V.monodromyGroup z) ≠ 0)
    (hi : ∀ g ∈ Δ, g.l ∈ formIsometries Q) : V.FiniteOptima := by
  let S := Q.map (algebraMap ℚ ℂ)
  have hu : IsUnit S.det := by
    change IsUnit ((algebraMap ℚ ℂ).mapMatrix Q).det
    rw [← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero _).mpr hn)
  have ht : S.transpose = S := congrArg (fun T => T.map (algebraMap ℚ ℂ)) hs
  have hd : finrank ℂ (NullPlane.skew S) ≤ 6 :=
    (SpinFull.finrank_skew S hu ht _ (fun _ h => h)).trans_eq card_four
  have h : (V.monodromyLie z).toSubmodule ≤ NullPlane.skew S := by
    intro X hX
    exact lie_formIsometries (lie_matrixClosure_subset (rational_formIsometries Q)
      hf (fun g hg => hi g hg.1) hX)
  obtain ⟨N, M, hN, hM, hc, he⟩ := hQ.operators hs hn
  exact Transvection.finite_in_submodule (A := A) _ hd h hN hM hc he

/-- Finitely many optima in every closed input on the smooth base. -/
theorem Variation.finiteOptima_split_four (hs : (V.Q z).transpose = V.Q z)
    (hQ : NullPlane (V.Q z)) : V.FiniteOptima := by
  apply V.finiteOptima_of_split_form z hs (V.polarized z z (V.covers z)).nondegenerate hQ
    (V.monodromyGroup z) (by simp)
  rintro _ ⟨γ, rfl⟩
  exact ⟨(V.transportChange γ).det_left_ne_zero, (pairing_isometry_iff _ _ _).mp
    (V.transportChange_isometry γ)⟩

/-- The proper period map case, including singular images and period dimension zero. -/
theorem BKU.split_four (S : StalkVariation A.M 4) (x : A.X)
    (Γ : Subgroup (RationalChange 4)) (hg : S.atlas.monodromyGroup x ≤ Γ)
    (hl : S.atlas.ArithmeticLevel A.smooth x Γ) (hp : IsProperMap (S.atlas.hodgePeriodMap hg A.smooth))
    (hs : (S.atlas.Q x).transpose = S.atlas.Q x) (hQ : NullPlane (S.atlas.Q x)) :
    (maximalMembers (BKU.atypical S.atlas hg)).Finite ∧ ZilberPink.locus (BKU.atypical S.atlas hg) ≠ univ :=
  BKU.of_pullbackZilberPink (S := A)
    (S.atlas.pullbackZilberPink_iff.mpr (S.atlas.finiteOptima_split_four x hs hQ)) x Γ hg hl hp

end
end ZilberPink.Coordinates
