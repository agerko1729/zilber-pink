import ZilberPink.Monodromy.InvariantSubspaces

/-!
# Maximal atypical subvarieties in two cases of rank four

## Invariant subspaces at finite index

The two-plane must be defined over the rationals. For a line or
hyperplane, complex invariance suffices. The theorem for period
images allows the alternative of a split orthogonal form.
-/

namespace ZilberPink.Coordinates
open Matrix Module Set
noncomputable section

variable {A : ModelObj} (V : Variation A.M 4) (z : A.X)

variable {Δ : Subgroup (RationalChange 4)}

section
variable (hi : Δ.relIndex (V.monodromyGroup z) ≠ 0)
    (U : Submodule ℂ (Vec 4)) (hU : ∀ g ∈ Δ, MapsTo g.l.mulVec U U)

include hi hU in
private theorem invariant_lie_line (hr : finrank ℂ U = 1) :
    ∃ u : Vec 4, u ≠ 0 ∧ ∀ X ∈ V.monodromyLie z, ∃ c : ℂ, X.mulVec u = c • u := by
  have : Nontrivial U := nontrivial_of_finrank_pos (by rw [hr]; decide)
  obtain ⟨v, hv⟩ := exists_ne (0 : U)
  have hn : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  let L : Submodule ℂ (Mat 4) :=
    { carrier := {X | X.mulVec v.val ∈ U}
      zero_mem' := by simp
      add_mem' := fun h k => by rw [mem_setOf_eq, add_mulVec]; exact U.add_mem h k
      smul_mem' := fun a X h => by rw [mem_setOf_eq, smul_mulVec]; exact U.smul_mem a h }
  have he : matrixClosure Δ ⊆ L := by
    intro X hX
    refine Submodule.span_le.mpr ?_ (MatrixWords.affine_mem_span hX.2)
    rintro _ ⟨g, hg, rfl⟩
    exact hU g hg v.property
  have hl := (lie_matrixClosure_subset (rational_matrixClosure Δ) hi
    (fun g hg => mem_matrixClosure Δ hg.1)).trans (lie_subset_submodule he)
  refine ⟨v.val, hn, fun X hX => ?_⟩
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hr hv (⟨X.mulVec v.val, hl hX⟩ : U)
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

include hi hU in
private theorem invariant_line_of_odd_dim (hle : Δ ≤ V.monodromyGroup z)
    (hr : finrank ℂ U = 1 ∨ finrank ℂ U = 3) :
    ∃ u : Vec 4, u ≠ 0 ∧ ∀ X ∈ V.monodromyLie z, ∃ c : ℂ, X.mulVec u = c • u := by
  rcases hr with hr | hr
  · exact invariant_lie_line V z hi U hU hr
  obtain ⟨W, hW, hw⟩ := V.monodromy_complement_of_finite_index A.smooth hle hi U hU
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, finrank_pi, Fintype.card_fin, hr] at hd
  exact invariant_lie_line V z hi W hw (by omega)

end

/-- In dimensions one and three the invariant space need not
be defined over the rationals. -/
theorem Variation.finiteOptima_reducible_four (hle : Δ ≤ V.monodromyGroup z)
    (hi : Δ.relIndex (V.monodromyGroup z) ≠ 0) (U : Submodule ℂ (Vec 4))
    (hn : U ≠ ⊥) (hp : U ≠ ⊤) (hU : ∀ g ∈ Δ, MapsTo g.l.mulVec U U)
    (hrat : finrank ℂ U = 2 → ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U) : V.FiniteOptima := by
  by_cases hd : finrank ℂ U = 2
  · exact Transvection.finite_of_invariant_plane V z Δ hle hi U (hrat hd) hU hd
  have hb : 0 < finrank ℂ U := by
    by_contra! he
    exact hn (Submodule.eq_of_le_of_finrank_le (bot_le : ⊥ ≤ U) (by simpa using he)).symm
  have ht : finrank ℂ U < 4 := by
    by_contra! he
    exact hp (Submodule.eq_of_le_of_finrank_le (le_top : U ≤ ⊤) (by simpa using he))
  obtain ⟨u, hu, h⟩ := invariant_line_of_odd_dim V z hi U hU hle (by omega)
  exact V.finiteOptima_of_orbitSpread (V.spread_of_small_monodromy A.smooth z
    (V.monodromyDimension_of_invariant_line z hu h))

/-- The period map and the singular-image test are at the given level.
The finite-index subgroup acts on the fiber at one marking. -/
theorem BKU.rank_four_locus (S : StalkVariation A.M 4) (x : A.X)
    (Γ : Subgroup (RationalChange 4)) (hg : S.atlas.monodromyGroup x ≤ Γ)
    (hl : S.atlas.ArithmeticLevel A.smooth x Γ) (hp : IsProperMap (S.atlas.hodgePeriodMap hg A.smooth))
    (Δ : Subgroup (RationalChange 4)) (hle : Δ ≤ S.atlas.monodromyGroup x)
    (hi : Δ.relIndex (S.atlas.monodromyGroup x) ≠ 0)
    (h : (∃ Q : Matrix (Fin 4) (Fin 4) ℚ, Q.transpose = Q ∧ Q.det ≠ 0 ∧ NullPlane Q ∧
            ∀ g ∈ Δ, g.l ∈ formIsometries Q) ∨
         (∃ U : Submodule ℂ (Vec 4), U ≠ ⊥ ∧ U ≠ ⊤ ∧ (∀ g ∈ Δ, MapsTo g.l.mulVec U U) ∧
            (finrank ℂ U = 2 → ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U))) :
    FiniteLocus (BKU.atypical S.atlas hg) ∧ ZilberPink.locus (BKU.atypical S.atlas hg) ≠ univ := by
  have hf : S.atlas.FiniteOptima := by
    rcases h with ⟨Q, hs, hn, hQ, hΔ⟩ | ⟨U, hn, ht, hU, hr⟩
    · exact S.atlas.finiteOptima_of_split_form x hs hn hQ Δ hi hΔ
    exact S.atlas.finiteOptima_reducible_four x hle hi U hn ht hU hr
  obtain ⟨hmax, hne⟩ := BKU.of_pullbackZilberPink (S := A)
    (S.atlas.pullbackZilberPink_iff.mpr hf) x Γ hg hl hp
  exact ⟨finiteLocus_of_finite_max A.smooth.1 _ hmax, hne⟩

end
end ZilberPink.Coordinates

/-!
## Tensor products of two rank-two systems

The product of two alternating polarizations is symmetric. Tensoring
a rational line in the first factor with the whole second factor gives
a totally isotropic plane. Independent unipotent loops realize
monodromy dimension six, as in the shifted Legendre example.
-/

namespace ZilberPink.Coordinates
open HodgeProduct Matrix Segre
noncomputable section

variable {A : ModelObj} (V W : Variation A.M 2) (z : A.X)

theorem Variation.split_tensor_pair (hV : (V.Q z).transpose = -V.Q z)
    (hW : (W.Q z).transpose = -W.Q z) :
    let Q := (V.tensorProduct W).Q z
    Q.transpose = Q ∧ NullPlane Q := by
  change (box (V.Q z) (W.Q z)).transpose = box (V.Q z) (W.Q z) ∧ NullPlane (box (V.Q z) (W.Q z))
  constructor
  · rw [box_transpose, hV, hW]
    exact Matrix.ext fun _ _ => neg_mul_neg _ _
  have h₀ : V.Q z 0 0 = 0 := by
    have h : V.Q z 0 0 = -V.Q z 0 0 := congrFun (congrFun hV 0) 0
    linarith
  let i : Fin 2 → Fin (2*2) := index (0 : Fin 2)
  have hi : i 0 ≠ i 1 := by decide
  refine ⟨Pi.single (i 0) 1, Pi.single (i 1) 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simpa using congrFun h (i 0)
  · intro c h; simpa [hi, hi.symm] using congrFun h (i 1)
  all_goals simp only [mulVec_single_one, single_one_dotProduct, col_apply, i, box_index, h₀, zero_mul]

/-- The two weights need not agree. -/
theorem Variation.finiteOptima_tensor_pair (hV : (V.Q z).transpose = -V.Q z)
    (hW : (W.Q z).transpose = -W.Q z) : (V.tensorProduct W).FiniteOptima := by
  obtain ⟨hs, hn⟩ := V.split_tensor_pair W z hV hW
  exact (V.tensorProduct W).finiteOptima_split_four z hs hn

open unitInterval
open scoped Topology ComplexOrder

/-- Both factors are transported along the same path. -/
theorem Variation.tensorProduct_transport {X : Type} [TopologicalSpace X] {n r s : ℕ}
    {B : ProjectiveModel X n} (V : Variation B r) (W : Variation B s) {x y : X}
    (γ : Path (B.point x) (B.point y)) :
    ((V.tensorProduct W).transportChange γ).l = box (V.transportChange γ).l (W.transportChange γ).l := by
  let U := V.tensorProduct W
  let K := fun t : I => ((U.transportAlong γ t)⁻¹).l * box (V.transportAlong γ t).l (W.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [U.transportAlong_near γ t, V.transportAlong_near γ t, W.transportAlong_near γ t]
      with u ⟨hu, he⟩ ⟨hv, hf⟩ ⟨hw, hg⟩
    have hh : (U.transition hu (U.covers _)).l =
        box (V.transition hv (V.covers _)).l (W.transition hw (W.covers _)).l :=
      box_map _ _ (Int.castRingHom ℂ)
    change U.transition hu _ * U.transportAlong γ u = U.transportAlong γ t at he
    change V.transition hv _ * V.transportAlong γ u = V.transportAlong γ t at hf
    change W.transition hw _ * W.transportAlong γ u = W.transportAlong γ t at hg
    unfold K
    rw [← he, ← hf, ← hg, _root_.mul_inv_rev, RationalChange.mul_l, RationalChange.mul_l, RationalChange.mul_l,
      ← box_mul, ← hh, mul_assoc, ← mul_assoc ((U.transition hu _)⁻¹).l, ← RationalChange.mul_l,
      inv_mul_cancel, RationalChange.one_l, one_mul]
  have h (n : ℕ) : RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin n → ℤ)) = 1 := by
    apply RationalChange.eq_of_left_eq
    simp [RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have he : (U.transportChange γ).v * box (V.transportChange γ).l (W.transportChange γ).l = 1 := by
    simpa only [K, Variation.transportAlong_one, Variation.transportAlong_zero, h, inv_one,
      RationalChange.inv_l, RationalChange.one_l, show (1 : RationalChange (r*s)).v = 1 from rfl,
      box_one, one_mul] using hc.apply_eq_of_preconnectedSpace 1 0
  change (U.transportChange γ).l = _
  rw [← mul_one (U.transportChange γ).l, ← he, ← mul_assoc, (U.transportChange γ).lv, one_mul]

/-- A square-zero element, its Hodge adjoint and their commutator
are independent. A commuting element with nonzero product adds a
fourth direction, ruling out all monodromy dimensions below six. -/
theorem Transvection.six_le_of_commuting_product {r : ℕ} (U : Variation A.M r) (z : A.X) {N M : Mat r}
    (hn : N ∈ U.monodromyLie z) (hm : M ∈ U.monodromyLie z)
    (hs : N^2 = 0) (hc : M*N = N*M) (h : N*M ≠ 0) : 6 ≤ U.monodromyDimension z := by
  have hn' : N ≠ 0 := by rintro rfl; exact h (zero_mul _)
  obtain ⟨Y, hy, he⟩ := U.exists_lie_monodromy_adjoint (U.normalMonodromy_smooth A.smooth z) hn
  have hp := Transvection.sandwich_ne_zero (weil_posDef (U.polarized z z (U.covers z))) he hn'
  let C := N*Y-Y*N
  have hC := (U.rational_algebraicMonodromy z).commutator_mem_lie hn hy
  have hs' := (pow_two N).symm.trans hs
  have hl : N*C = -(N*Y*N) := by unfold C; rw [mul_sub, ← mul_assoc, hs', zero_mul, zero_sub, mul_assoc]
  have hr : C*N = N*Y*N := by unfold C; rw [sub_mul, mul_assoc Y, hs', mul_zero, sub_zero]
  let X : Fin 4 → (U.monodromyLie z).toSubmodule := ![⟨N, hn⟩, ⟨Y, hy⟩, ⟨C, hC⟩, ⟨M, hm⟩]
  have hi : LinearIndependent ℂ X := by
    refine Fintype.linearIndependent_iff.mpr fun c ha i => ?_
    rw [Fin.sum_univ_four] at ha
    have eq : c 0 • N + c 1 • Y + c 2 • C + c 3 • M = 0 := congrArg Subtype.val ha
    have el := congrArg (fun T => N*T) eq
    have er := congrArg (fun T => T*N) eq
    simp only [mul_add, mul_smul_comm, hs', smul_zero, zero_add, hl, mul_zero] at el
    simp only [add_mul, smul_mul_assoc, hs', smul_zero, zero_add, hr, hc, zero_mul] at er
    have ep := congrArg (fun T => N*T) er
    simp only [mul_add, mul_smul_comm, ← mul_assoc, hs', zero_mul, smul_zero, add_zero, mul_zero] at ep
    have h₁ := (smul_eq_zero.mp ep).resolve_right hp
    rw [h₁, zero_smul, zero_add, smul_neg] at el
    rw [h₁, zero_smul, zero_add] at er
    have e : (2 : ℂ) • c 3 • (N*M) = 0 := by rw [two_smul]; rwa [neg_add_eq_zero.mp el] at er
    have h₃ := (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num))).resolve_right h
    rw [h₃, zero_smul, add_zero] at eq
    obtain ⟨h₀, _, h₂⟩ := Transvection.independent hn' hs hp eq
    fin_cases i <;> assumption
  have hd : 4 ≤ U.monodromyDimension z := hi.fintype_card_le_finrank
  have := U.monodromy_dimensions A.smooth z
  omega

/-- Each factor has a nonidentity unipotent return on a loop
with identity return in the other factor. -/
theorem Variation.tensor_pair_dimension (hV : (V.Q z).transpose = -V.Q z)
    (hW : (W.Q z).transpose = -W.Q z) (hx : V.HasUnipotentLoop W z) (hy : W.HasUnipotentLoop V z) :
    (V.tensorProduct W).monodromyDimension z = 6 := by
  let U := V.tensorProduct W
  have hg : U.algebraicMonodromy z ⊆ formIsometries (U.Q z) := by
    apply matrixClosure_le _ (rational_formIsometries _)
    rintro _ ⟨γ, rfl⟩
    exact ⟨(U.transportChange γ).det_left_ne_zero, (pairing_isometry_iff _ _ _).mp (U.transportChange_isometry γ)⟩
  have hs := congrArg (fun Q => Q.map (algebraMap ℚ ℂ)) (V.split_tensor_pair W z hV hW).1
  have hu : U.monodromyDimension z ≤ 6 := by
    refine (SpinFull.finrank_skew _ (U.polarized z z (U.covers z)).form_unit hs _ ?_).trans_eq (by decide)
    exact fun _ ht => lie_formIsometries
      (lieSpace_mono (U.rational_algebraicMonodromy z) (rational_formIsometries _) hg ht)
  obtain ⟨γ, hγ, hx, hsx⟩ := (V.hasUnipotentLoop_iff_path W).mp hx
  obtain ⟨δ, hδ, hy, hsy⟩ := (W.hasUnipotentLoop_iff_path V).mp hy
  let X := (V.transportChange γ).l - 1
  let Y := (W.transportChange δ).l - 1
  let N := box X (1 : Mat 2)
  let M := box (1 : Mat 2) Y
  have hn : N^2 = 0 := by
    unfold N; rw [pow_two, box_mul, ← pow_two X, show X^2 = 0 from hsx]
    exact Matrix.ext fun _ _ => zero_mul _
  have hm : M^2 = 0 := by
    unfold M; rw [pow_two, box_mul, ← pow_two Y, show Y^2 = 0 from hsy]
    exact Matrix.ext fun _ _ => mul_zero _
  have hh (η : Path (A.M.point z) (A.M.point z)) {T : Mat 4} (ht : T^2 = 0)
      (he : (U.transportChange η).l - 1 = T) : T ∈ U.monodromyLie z := by
    apply (U.rational_algebraicMonodromy z).squareZero_mem_lie _ ht
    rw [← he, add_sub_cancel]
    exact mem_matrixClosure _ ⟨η, rfl⟩
  have hn' : N ∈ U.monodromyLie z := by
    apply hh γ hn
    rw [V.tensorProduct_transport W, hγ, ← box_one (r:=2) (s:=2) (K:=ℂ)]
    exact Matrix.ext fun _ _ => (sub_mul _ _ _).symm
  have hm' : M ∈ U.monodromyLie z := by
    apply hh δ hm
    rw [V.tensorProduct_transport W, hδ, ← box_one (r:=2) (s:=2) (K:=ℂ)]
    exact Matrix.ext fun _ _ => (mul_sub _ _ _).symm
  have hp : N*M ≠ 0 := by
    unfold N M; rw [box_mul, mul_one, one_mul]
    intro h
    have ne {B : Mat 2} (hb : B ≠ 1) : ∃ i j, B i j ≠ (1 : Mat 2) i j := by
      by_contra! he
      exact hb (Matrix.ext he)
    obtain ⟨i, j, hij⟩ := ne hx
    obtain ⟨k, l, hkl⟩ := ne hy
    have e := congrFun (congrFun h (index i k)) (index j l)
    rw [box_index] at e
    exact mul_ne_zero (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hkl) e
  have hc : M*N = N*M := by unfold N M; rw [box_mul, box_mul, mul_one, one_mul, one_mul, mul_one]
  exact hu.antisymm (Transvection.six_le_of_commuting_product U z hn' hm' hn hc hp)

end
end ZilberPink.Coordinates

namespace ZilberPink.Legendre
open Coordinates AffineLine

/-- The two Legendre parameters are t and t − 1 on the line punctured at 0, 1 and 2. -/
theorem tensor_pair_ranks (z : Space triple) :
    (first.variation.tensorProduct second.variation).monodromyDimension z = 6 ∧
      (first.variation.tensorProduct second.variation).FiniteOptima := by
  let A : ModelObj := ⟨Space triple, 2, model triple, smooth triple⟩
  have h (P : Parameter (model triple)) : (P.variation.Q z).transpose = -P.variation.Q z := by
    have hp := P.variation.polarized z z (P.variation.covers z)
    rw [show P.variation.weight = 1 from rfl] at hp
    ext i j
    simpa using hp.parity j i
  exact ⟨Variation.tensor_pair_dimension (A := A) _ _ z (h first) (h second)
    (first_loop.change_point z) (second_loop.change_point z),
    Variation.finiteOptima_tensor_pair (A := A) _ _ z (h first) (h second)⟩

end ZilberPink.Legendre
