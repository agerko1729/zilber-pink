import ZilberPink.OrbitLoss.Complement
import ZilberPink.BKUAnchorMonodromyRank
import ZilberPink.ABATorus
import ZilberPink.WeilHarmonicGrade

/-!
# Transport and adjoint Hodge indices

Bounds on the indices of the whole generic Lie algebra can be
tested in the marking at any one point.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open GradeProjection Matrix Module Set
noncomputable section

variable {r : ℕ} {B : ModelObj} (V : Variation B.M r)

private theorem grade_of_flags {w : ℤ} {a : Fin r → ℤ} {Q P : Matrix (Fin r) (Fin r) ℚ}
    {T S : Mat r} (hT : Polarized w a Q T) (hS : Polarized w a P S)
    (he : ∀ p, step a T p = step a S p) : grade w a T = grade w a S := by
  apply WeilHarmonic.matrix_eq_of_piece (a := a) hT.basis
  intro p v hv
  rw [grade_piece w hT.basis hv, grade_piece w hS.basis ((hT.piece_eq_of_step_eq hS he p) ▸ hv)]

/-- Transport and a change of frame in the generic domain intertwine
the two adjoint gradings on the respective generic Lie algebras. -/
theorem exists_transport_grading (x y : B.X) :
    ∃ F : Mat r →ₗ[ℂ] Mat r, Function.Injective F ∧
      MapsTo F (lieSpace (V.rational_genericGroup B.smooth y))
        (lieSpace (V.rational_genericGroup B.smooth x)) ∧
      ∀ X, F (bracket (grade V.weight V.label (V.H y y)) X) =
        bracket (grade V.weight V.label (V.H x x)) (F X) := by
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point y) (B.M.point x)
  let e := V.transportChange γ
  let G := V.rational_genericGroup B.smooth x
  obtain ⟨_, T, ht, he⟩ := V.transportedFrame_mem_hodgeDomain B.smooth γ
  have hT := realIdentityGroup_subset ht
  have u := isUnit_iff_ne_zero.mpr (G.det_ne hT)
  have hY := V.polarized_transportedFrame γ
  have hX := (V.polarized x x (V.covers x)).of_real_similitude_group
    (V.genericGroup_le_similitudeGroup B.smooth x) ht
  let F := (sandwich T⁻¹ T).comp (sandwich e.l e.v)
  have hi : Function.Injective F := by
    intro X Y heq
    have eq : e.act X = e.act Y := sandwich_inj u heq
    exact (e.reverse_act X).symm.trans ((congrArg e.reverse.act eq).trans (e.reverse_act Y))
  have hm (X Y : Mat r) : F (X*Y) = F X * F Y := by
    change T⁻¹ * e.act (X*Y) * T = (T⁻¹ * e.act X * T) * (T⁻¹ * e.act Y * T)
    rw [e.act_mul]
    simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ u]
  have ha : F (grade V.weight V.label (V.H y y)) = grade V.weight V.label (V.H x x) := by
    have eq := grade_of_flags hY hX he
    have move (U Z : Mat r) :
        grade V.weight V.label (U*Z) = U * grade V.weight V.label Z * U⁻¹ := by
      simp only [grade, Matrix.mul_inv_rev, mul_assoc]
    change grade V.weight V.label (e.l * V.H y y) = grade V.weight V.label (T * V.H x x) at eq
    rw [move, move, Matrix.inv_eq_right_inv e.lv] at eq
    change T⁻¹ * (e.l * grade V.weight V.label (V.H y y) * e.v) * T = _
    rw [eq]
    simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, T.nonsing_inv_mul u, mul_one]
  have hg (X : Mat r) : F (bracket (grade V.weight V.label (V.H y y)) X) =
      bracket (grade V.weight V.label (V.H x x)) (F X) := by
    change F (_*X - X*_) = _*F X - F X*_
    rw [map_sub, hm, hm, ha]
  refine ⟨F, hi, ?_, hg⟩
  intro X hX'
  have hu : sandwich T⁻¹ T 1 = 1 := by
    change T⁻¹*1*T=1
    rw [mul_one, nonsing_inv_mul _ u]
  exact G.sandwich_lie (G.inv_mem hT) hT hu (e.maps_lie (V.transport_maps_genericGroup γ) hX')

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## Horizontal specialization and adjoint Hodge level

A strict specialization in a rationally simple generic Lie algebra
cannot account for all nonhorizontal directions if an adjoint Hodge
type of absolute index at least three occurs.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open GradeProjection Matrix Set
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {F X Y P : Mat r}

/-- The filtration step F^(-k) on endomorphisms in the splitting frame. -/
def filtrationSpace (a : Fin r → ℤ) (F : Mat r) (k : ℤ) : Submodule ℂ (Mat r) where
  carrier := {X | ∀ i j, a i + k < a j → (F⁻¹ * X * F) i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy i j h
    simp only [mul_add, add_mul, Matrix.add_apply, hx i j h, hy i j h, add_zero]
  smul_mem' := by
    intro c X hx i j h
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, hx i j h, smul_zero]

abbrev horizontalSpace (a : Fin r → ℤ) (F : Mat r) := filtrationSpace a F 1

theorem filtrationSpace_mul {k l : ℤ} (hF : F.det ≠ 0)
    (hx : X ∈ filtrationSpace a F k) (hy : Y ∈ filtrationSpace a F l) :
    X * Y ∈ filtrationSpace a F (k + l) := by
  intro i j h
  have he : F⁻¹ * (X * Y) * F = (F⁻¹ * X * F) * (F⁻¹ * Y * F) := by
    simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hF)]
  rw [he, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro m _
  by_cases hm : a i + k < a m
  · rw [hx i m hm, zero_mul]
  rw [hy m j (by omega), mul_zero]

theorem filtrationSpace_zero (a : Fin r → ℤ) (hF : F.det ≠ 0) :
    filtrationSpace a F 0 = parabolicSpace a F := by
  ext T
  change _ ↔ T ∈ parabolic a F
  rw [← lowerCoordinates_eq_zero_iff a F T (isUnit_iff_ne_zero.mpr hF)]
  constructor
  · intro h
    funext ij
    exact h _ _ (by simpa using (Finset.mem_filter.mp ij.property).2)
  intro h i j hij
  exact congrFun h ⟨(i, j), by simp [lowerEntries]; omega⟩

theorem parabolic_le_horizontal (a : Fin r → ℤ) (hF : F.det ≠ 0) :
    parabolicSpace a F ≤ horizontalSpace a F := by
  rw [← filtrationSpace_zero a hF]
  exact fun _ ht i j hij => ht i j (by omega)

theorem parabolic_inv (hP : P.det ≠ 0) (hp : P ∈ parabolicSpace a F) :
    P⁻¹ ∈ parabolicSpace a F := by
  intro p v hv
  let S := stepSpace a F p
  let f : S →ₗ[ℂ] S := P.mulVecLin.restrict (hp p)
  have he (u : Vec r) : P⁻¹.mulVec (P.mulVec u) = u := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hP), one_mulVec]
  have hi : Function.Injective f := by
    intro u t h
    apply Subtype.ext
    have hh : P.mulVec u.val = P.mulVec t.val := congrArg Subtype.val h
    exact (he _).symm.trans ((congrArg P⁻¹.mulVec hh).trans (he _))
  obtain ⟨u, hu⟩ := LinearMap.surjective_of_injective hi ⟨v, hv⟩
  rw [← show P.mulVec u.val = v from congrArg Subtype.val hu, he]
  exact u.property

theorem horizontalSpace_conjugate (hF : F.det ≠ 0) (hP : P.det ≠ 0)
    (hp : P ∈ parabolicSpace a F) (hX : X ∈ horizontalSpace a F) :
    P⁻¹ * X * P ∈ horizontalSpace a F := by
  have hi := parabolic_inv hP hp
  rw [← filtrationSpace_zero a hF] at hi hp
  exact filtrationSpace_mul hF (filtrationSpace_mul hF hi hX) hp

/-- Kill all components in a finite list of adjoint Hodge indices.
No choice of ordered basis of a Lie subalgebra is required. -/
private def kill (f : Mat r →ₗ[ℂ] Mat r) : List ℤ → Mat r →ₗ[ℂ] Mat r
  | [] => LinearMap.id
  | n :: ns => (f - ((2 * n : ℤ) : ℂ) • LinearMap.id).comp (kill f ns)

private theorem kill_cons (f : Mat r →ₗ[ℂ] Mat r) (n : ℤ) (ns : List ℤ) (X : Mat r) :
    kill f (n :: ns) X = f (kill f ns X) - ((2 * n : ℤ) : ℂ) • kill f ns X := rfl

private theorem kill_mem {f : Mat r →ₗ[ℂ] Mat r} {U : Submodule ℂ (Mat r)}
    (hf : ∀ X ∈ U, f X ∈ U) (ns : List ℤ) (hx : X ∈ U) : kill f ns X ∈ U := by
  induction ns with
  | nil => exact hx
  | cons n ns ih => exact U.sub_mem (hf _ ih) (U.smul_mem _ ih)

private theorem kill_entry (hF : F.det ≠ 0) (ns : List ℤ) (X : Mat r) (i j : Fin r) :
    sandwich F⁻¹ F (kill (bracket (grade w a F)) ns X) i j = 0 ↔
      a i - a j ∈ ns ∨ sandwich F⁻¹ F X i j = 0 := by
  induction ns with
  | nil => simp [kill]
  | cons n ns ih =>
    rw [kill_cons, map_sub, Matrix.sub_apply, bracket_coord w a hF, map_smul,
      Matrix.smul_apply, smul_eq_mul, ← sub_mul, mul_eq_zero, sub_eq_zero, Int.cast_inj, ih]
    rw [List.mem_cons, or_assoc, show 2 * (a i - a j) = 2 * n ↔ a i - a j = n by omega]

private theorem kill_zero (hF : F.det ≠ 0) (ns : List ℤ) (X : Mat r) :
    kill (bracket (grade w a F)) ns X = 0 ↔
      ∀ i j, a i - a j ∉ ns → (F⁻¹ * X * F) i j = 0 := by
  constructor
  · intro he i j hij
    exact ((kill_entry (w := w) (a := a) hF ns X i j).mp (by rw [he, map_zero]; rfl)).resolve_left hij
  intro h
  apply sandwich_inj (isUnit_iff_ne_zero.mpr hF)
  ext i j
  rw [map_zero, Matrix.zero_apply, kill_entry hF]
  by_cases hi : a i - a j ∈ ns
  · exact Or.inl hi
  exact Or.inr (h i j hi)

private def indices (a : Fin r → ℤ) (S : Set ℤ) : List ℤ := by
  classical
  exact ((Finset.univ.image (fun ij : Fin r × Fin r => a ij.1 - a ij.2)).filter (· ∈ S)).toList

private theorem mem_indices (S : Set ℤ) (i j : Fin r) :
    a i - a j ∈ indices a S ↔ a i - a j ∈ S := by
  classical
  simp only [indices, Finset.mem_toList, Finset.mem_filter]
  exact and_iff_right (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)

private theorem kill_filtration (w : ℤ) (hF : F.det ≠ 0) (k : ℤ) (X : Mat r) :
    kill (bracket (grade w a F)) (indices a (Ici (-k))) X = 0 ↔ X ∈ filtrationSpace a F k := by
  rw [kill_zero hF]
  simp only [mem_indices, mem_Ici, not_le]
  exact ⟨fun h i j hij => h i j (by omega), fun h i j hij => h i j (by omega)⟩

/-- Projecting along H preserves the filtration because the grading
acts on both H and the complement. -/
theorem horizontal_of_disjoint {H C : Submodule ℂ (Mat r)} (hF : F.det ≠ 0)
    (hd : Disjoint H C) (hh : ∀ X ∈ H, bracket (grade w a F) X ∈ H)
    (hc : ∀ X ∈ C, bracket (grade w a F) X ∈ C)
    (hg : C ≤ H ⊔ horizontalSpace a F) : C ≤ horizontalSpace a F := by
  let f := bracket (grade w a F)
  let ns := indices a (Ici (-1))
  intro T ht
  obtain ⟨A, hA, B, hB, he⟩ := Submodule.mem_sup.mp (hg ht)
  have hb : kill f ns B = 0 := (kill_filtration w hF 1 B).mpr hB
  have hT : kill f ns T ∈ H := by
    rw [← he, map_add, hb, add_zero]
    exact kill_mem hh ns hA
  have ht' : kill f ns T ∈ C := kill_mem hc ns ht
  exact (kill_filtration w hF 1 T).mp (hd.le_bot ⟨hT, ht'⟩)

/-- A space generated by horizontal directions and their first
brackets lies in filtration step F⁻². -/
theorem filtration_two_of_generated {I C : Submodule ℂ (Mat r)}
    (hF : F.det ≠ 0) (hc : C ≤ horizontalSpace a F)
    (hmin : ∀ W : Submodule ℂ (Mat r), C ≤ W →
      (∀ X ∈ C, ∀ Y ∈ C, X * Y - Y * X ∈ W) → I ≤ W) :
    I ≤ filtrationSpace a F 2 := by
  have hm : C ≤ filtrationSpace a F 2 := by
    intro T ht i j hij
    exact hc ht i j (show a i + 1 < a j by omega)
  have ht (X : Mat r) (hx : X ∈ C) (Y : Mat r) (hy : Y ∈ C) :
      X * Y ∈ filtrationSpace a F 2 := by
    rw [show (2 : ℤ) = 1 + 1 by rfl]
    exact filtrationSpace_mul (a := a) (k := 1) (l := 1) hF (hc hx) (hc hy)
  apply hmin (filtrationSpace a F 2) hm
  exact fun X hx Y hy => (filtrationSpace a F 2).sub_mem (ht X hx Y hy) (ht Y hy X hx)

set_option maxHeartbeats 800000 in
/-- At loss one only one direction in the trace complement lowers
the filtration. Bracketing it with itself gives zero, so the
generated space does not acquire any index below minus one. -/
theorem filtration_one_of_generated {B : ModelObj} (V : Variation B.M r) (x : B.X)
    {I C : Submodule ℂ (Mat r)}
    (ht : TraceComplement (lieSpace (V.rational_genericGroup B.smooth x)) (V.pointLieSpace x) C)
    (hd : V.data.a (whole B.X) - V.pointOrbitRank x = 1)
    (hc : C ≤ horizontalSpace V.label (V.H x x))
    (hmin : ∀ W : Submodule ℂ (Mat r), C ≤ W →
      (∀ X ∈ C, ∀ Y ∈ C, X * Y - Y * X ∈ W) → I ≤ W) :
    I ≤ filtrationSpace V.label (V.H x x) 1 := by
  let G := lieSpace (V.rational_genericGroup B.smooth x)
  let H := V.pointLieSpace x
  let S := filtrationSpace V.label (V.H x x)
  let A := grade V.weight V.label (V.H x x)
  let T := kill (bracket A) (indices V.label (Ici 0))
  have hf := (V.polarized x x (V.covers x)).basis
  have ha : A ∈ H := grade_mem_lie _ _ _ hf
  have hk : T.ker = S 0 := by
    ext X
    exact kill_filtration V.weight hf 0 X
  have hH : H.map T ≤ H := by
    rintro _ ⟨X, hx, rfl⟩
    exact kill_mem (GradingLie.closed_lie (V.markedGroup_rational (V.covers x)) A ha) _ hx
  have hC : C.map T ≤ C := by
    rintro _ ⟨X, hx, rfl⟩
    exact kill_mem (ht.stable A ha) _ hx
  have hr (U : Submodule ℂ (Mat r)) :
      Filtered.rank (parabolicSpace V.label (V.H x x)) U = (Module.finrank ℂ (U.map T) : ℤ) := by
    have h := Filtered.map_add_kernel T U
    rw [hk, show S 0 = parabolicSpace V.label (V.H x x) from filtrationSpace_zero _ hf] at h
    unfold Filtered.rank
    omega
  have hdim : Module.finrank ℂ (C.map T) = 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (H.map T) (C.map T)
    have he : H ⊔ C = G := ht.sup_eq
    rw [(ht.disjoint.mono hH hC).eq_bot, finrank_bot, add_zero, ← Submodule.map_sup, he] at h
    rw [V.domain_eq_generic_rank (B := B) x, Variation.pointOrbitRank, hr, hr] at hd
    change (Module.finrank ℂ (G.map T) : ℤ) - Module.finrank ℂ (H.map T) = 1 at hd
    omega
  have hb (X Y : Mat r) (hx : X ∈ S 1) (hy : Y ∈ S 0) : X * Y - Y * X ∈ S 1 :=
    (S 1).sub_mem (filtrationSpace_mul hf hx hy) (filtrationSpace_mul hf hy hx)
  apply hmin (S 1) hc
  intro X hx Y hy
  by_cases hz : T X = 0
  · have h₀ : X ∈ S 0 := hk ▸ (show X ∈ T.ker from hz)
    rw [← neg_sub]
    exact (S 1).neg_mem (hb Y X (hc hy) h₀)
  let u : C.map T := ⟨T X, X, hx, rfl⟩
  have hu : u ≠ 0 := fun h => hz (congrArg Subtype.val h)
  obtain ⟨c, he⟩ := exists_smul_eq_of_finrank_eq_one hdim hu (⟨T Y, Y, hy, rfl⟩ : C.map T)
  have h₀ : Y - c • X ∈ S 0 := by
    rw [← hk, LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero]
    exact congrArg Subtype.val he.symm
  have h := hb X (Y - c • X) (hc hx) h₀
  rwa [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sub_sub_sub_cancel_right] at h

/-- For a grading-stable space with nondegenerate trace pairing the
opposite bound is automatic. Components of index greater than k
could pair only with the missing components of index less than -k. -/
theorem width_of_filtration {G : Submodule ℂ (Mat r)} {k : ℤ} (hF : F.det ≠ 0)
    (hs : ∀ X ∈ G, bracket (grade w a F) X ∈ G)
    (hn : ∀ X ∈ G, (∀ Y ∈ G, (X * Y).trace = 0) → X = 0)
    (hf : G ≤ filtrationSpace a F k) (hx : X ∈ G) :
    ∀ i j, k < |a i - a j| → (F⁻¹ * X * F) i j = 0 := by
  let f := bracket (grade w a F)
  let ns := indices a (Iic k)
  let T := kill f ns X
  have hu := isUnit_iff_ne_zero.mpr hF
  have hz : T = 0 := by
    apply hn T (kill_mem hs ns hx)
    intro Y hy
    have he : ((F⁻¹ * T * F) * (F⁻¹ * Y * F)).trace = (T * Y).trace := by
      simp only [mul_assoc, mul_nonsing_inv_cancel_left _ _ hu]
      rw [trace_mul_comm F⁻¹, mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
    rw [← he]
    change ∑ i, ∑ j, (F⁻¹ * T * F) i j * (F⁻¹ * Y * F) j i = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases h : a i - a j ≤ k
    · apply mul_eq_zero.mpr
      left
      exact (kill_entry hF ns X i j).mpr (Or.inl ((mem_indices _ _ _).mpr h))
    rw [hf hy j i (by omega), mul_zero]
  intro i j hij
  rcases lt_abs.mp hij with h | h
  · exact (kill_zero hF ns X).mp hz i j (fun h' => h.not_ge ((mem_indices _ _ _).mp h'))
  exact hf hx i j (by omega)

variable {B : ModelObj} (V : Variation B.M r)

/-- A bound on adjoint Hodge indices in the generic Lie algebra,
independent of the Hodge range of the original representation. -/
def LevelAtMost (k : ℤ) : Prop :=
  ∀ (x : B.X) (X : Mat r), X ∈ lieSpace (V.rational_genericGroup B.smooth x) →
    ∀ i j, k < |V.label i - V.label j| → ((V.H x x)⁻¹ * X * V.H x x) i j = 0

abbrev LevelAtMostOne := LevelAtMost V 1
abbrev LevelAtMostTwo := LevelAtMost V 2

/-- For a generic Lie algebra it suffices to check the lower bound
on the adjoint Hodge indices at one point. -/
theorem level_iff_filtration (x : B.X) (k : ℤ) :
    LevelAtMost V k ↔ lieSpace (V.rational_genericGroup B.smooth x) ≤
      filtrationSpace V.label (V.H x x) k := by
  refine ⟨fun h X hX i j hij => h x X hX i j (lt_abs.mpr (Or.inr (by omega))), ?_⟩
  intro hx y X hX
  let D := fun z => bracket (grade V.weight V.label (V.H z z))
  obtain ⟨E, hi, hm, he⟩ := exists_transport_grading V x y
  change ∀ U, E (D y U) = D x (E U) at he
  have eq (ns : List ℤ) (T : Mat r) : E (kill (D y) ns T) = kill (D x) ns (E T) := by
    induction ns with
    | nil => rfl
    | cons n ns ih => rw [kill_cons, kill_cons, map_sub, map_smul, he, ih]
  let G := V.rational_genericGroup B.smooth y
  have hy := (V.polarized y y (V.covers y)).basis
  have ha : grade V.weight V.label (V.H y y) ∈ lieSpace G :=
    lieSpace_mono (V.markedGroup_rational (V.covers y)) G
      (pointGroup_le _ _ _ G (V.torus_subset_genericGroup y)) (grade_mem_lie _ _ _ hy)
  refine width_of_filtration hy (GradingLie.closed_lie G _ ha) (generic_nondegenerate V y) ?_ hX
  intro T ht
  apply (kill_filtration V.weight hy k T).mp
  apply hi
  rw [map_zero, eq]
  exact (kill_filtration V.weight (V.polarized x x (V.covers x)).basis k (E T)).mpr (hx (hm ht))

theorem level_one_iff_horizontal (x : B.X) :
    LevelAtMostOne V ↔ lieSpace (V.rational_genericGroup B.smooth x) ≤
      horizontalSpace V.label (V.H x x) :=
  level_iff_filtration V x 1

end
end ZilberPink.Coordinates.OrbitLoss
