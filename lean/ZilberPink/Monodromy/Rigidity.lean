import ZilberPink.Monodromy.Width
import ZilberPink.AdjointMeridianDyadic
import ZilberPink.RationalCurves.Monodromy
import ZilberPink.Recenter.Descent

/-!
# Rank tests for arithmetic rigidity on a punctured line
-/

/-!
## Scott's lower bound for the moving adjoint

There are no fixed vectors in the moving monodromy Lie algebra.
Its nondegenerate invariant Killing form gives the same conclusion
in the dual. Scott's inequality thus bounds the sum of the ranks
of the differences from the identity in a meridian circuit.
-/

namespace ZilberPink.Scott

open Matrix Module
noncomputable section

variable {K G : Type} [Field K] [Group G] {r n : ℕ} {a : Fin n → G}
local notation "W" => (Fin r → K)

theorem Circuit.rank_lower (c : Circuit a) (ρ : G →* Mat K r)
    (hk : ∀ x, (∀ g, (ρ g).mulVec x = x) → x = 0)
    (hd : ∀ f : W →ₗ[K] K, (∀ g x, f ((ρ g).mulVec x) = f x) → f = 0) :
    2*r ≤ ∑ i, (ρ (a i)-1).rank := by
  let T := fun i => ρ (c.stops i)
  let D := fun i : Fin n => T i.succ - T i.castSucc
  have hz (x : W) : ∑ i, (D i).mulVecLin x = 0 := by
    simp only [D, mulVecLin_apply, sub_mulVec]
    exact sum_steps (fun i => (T i).mulVec x) (by simp [T, c.start, c.finish])
  have hfixed (x : W) (he : ∀ i, (D i).mulVecLin x = 0) : x = 0 := by
    have ht (i) : (T i).mulVec x = x := by
      have hi := constant_steps (fun i => (T i).mulVec x) (by simpa [D, sub_mulVec, sub_eq_zero] using he) i
      simpa [T, c.start] using hi
    apply hk x
    apply c.everywhere (p := fun g => (ρ g).mulVec x = x) ht
    · intro g h hg hh
      rw [map_mul, ←mulVec_mulVec, hh, hg]
    intro g hg
    nth_rw 1 [←hg]
    rw [mulVec_mulVec, ←map_mul, inv_mul_cancel, map_one, one_mulVec]
  have hdual (f : W →ₗ[K] K) (he : ∀ i x, f ((D i).mulVecLin x) = 0) : f = 0 := by
    apply hd f
    refine c.everywhere (p := fun g => ∀ x, f ((ρ g).mulVec x) = f x)
      (fun i x => ?_) (fun g h hg hh x => ?_) (fun g hg x => ?_)
    · have ht := constant_steps (fun i => f ((T i).mulVec x)) (fun j => by
        simpa [D, sub_mulVec, sub_eq_zero] using he j x) i
      simpa [T, c.start] using ht
    · rw [map_mul, ←mulVec_mulVec, hg, hh]
    rw [←hg ((ρ g⁻¹).mulVec x), mulVec_mulVec, ←map_mul, mul_inv_cancel, map_one, one_mulVec]
  have h := changes_bound (fun i => (D i).mulVecLin) hz hfixed hdual
  rw [finrank_pi, Fintype.card_fin] at h
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  change (D i).rank ≤ _
  rcases c.step i with hi|hi
  · rw [show D i = T i.castSucc * (ρ (a i)-1) by simp [D, T, hi, mul_sub]]
    exact rank_mul_le_right _ _
  rw [show D i = -(T i.succ) * (ρ (a i)-1) by simp [D, T, hi, neg_mul, mul_sub]; abel]
  exact rank_mul_le_right _ _

end
end ZilberPink.Scott

namespace ZilberPink.GroupRigidity

open Set Matrix Coordinates AffineLine PathCover RiemannCover.Inertia
noncomputable section

variable {P : Finset ℂ} {r n : ℕ} {V : Variation (model P) r} {z : Space P}

theorem moving_rank_lower (D : V.MonodromySplit (smooth P) z)
    {x : punctured P} (b : MeridianCircuit x n) :
    2*D.s ≤ ∑ i, (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i)-1).rank := by
  let W := D.moving.variation
  let ρ := W.loopMatrices (classicalLine P) x
  let y := (model P).value (classicalLine P x)
  have he : range ρ = RationalChange.l '' (W.monodromyGroup y : Set _) := W.loopMatrices_range _ _
  have hρ (g) : ρ g ∈ D.E.bracketGroup := by
    obtain ⟨e, hh, h⟩ := he.subset (mem_range_self g)
    rw [←h]
    exact monodromy_preserves_bracket D y (mem_matrixClosure _ hh)
  have hk (v : Vec D.s) (h : ∀ g, (ρ g).mulVec v = v) : v = 0 := by
    refine fixed_zero D y v fun e he' => ?_
    obtain ⟨g, hg⟩ := he.symm.subset ⟨e, he', rfl⟩
    rw [←hg]
    exact h g
  exact b.circuit.rank_lower ρ hk (dual_fixed_zero D ρ hρ hk)

end
end ZilberPink.GroupRigidity

/-!
## Unipotent meridians and arithmetic rigidity

For a moving Lie algebra of dimension s, let k count the meridians
with nonidentity action and let m be the multiplicity of any Hodge
index. If the meridians act unipotently, their moved ranks sum to
at least 2s and at most k(s − m). At an algebraic base point,
equality gives a moving loop realization for arbitrary punctures.
For algebraic punctures it also gives an arithmetic connection and
a dyadic adjoint. Three punctures and at most three moving Hodge
indices suffice.
-/

namespace ZilberPink.GroupRigidity

open Matrix Coordinates AffineLine PathCover RiemannCover.Inertia Trace Arithmetic
open PlaneVariation Fuchsian.Physical
noncomputable section

variable {P : Finset ℂ} {x : punctured P} {r n : ℕ}

def activeMeridians (V : Variation (model P) r) (b : MeridianCircuit x n) : Finset (Fin n) :=
  Finset.univ.filter fun i => V.loopMatrices (classicalLine P) x (b.loop i) ≠ 1

theorem rank_sum_le (V : Variation (model P) r) (b : MeridianCircuit x n)
    (hT : ∀ i, IsNilpotent (V.loopMatrices (classicalLine P) x (b.loop i)-1)) (p : ℤ) :
    ∑ i, (V.loopMatrices (classicalLine P) x (b.loop i)-1).rank ≤
      (activeMeridians V b).card * (r - (Finset.univ.filter fun j => V.label j = p).card) := by
  let f := fun i => (V.loopMatrices (classicalLine P) x (b.loop i)-1).rank
  have hz : ∑ i ∈ activeMeridians V b, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have he : V.loopMatrices (classicalLine P) x (b.loop i) = 1 := by
      simpa [activeMeridians] using hi
    simp [f, he]
  calc
    ∑ i, f i = ∑ i ∈ activeMeridians V b, f i := hz.symm
    _ ≤ ∑ _ ∈ activeMeridians V b, (r - (Finset.univ.filter fun j => V.label j = p).card) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hh := V.rank_meridian (b.meridian i) (hT i) p
      exact Nat.le_sub_of_add_le hh
    _ = _ := by simp

variable {V : Variation (model P) r} {z : Space P} (D : V.MonodromySplit (smooth P) z)

theorem moving_cusp_bound (b : MeridianCircuit x n)
    (hT : ∀ i, IsNilpotent (D.moving.variation.loopMatrices (classicalLine P) x (b.loop i)-1))
    (p : ℤ) :
    2*D.s ≤ (activeMeridians D.moving.variation b).card *
      (D.s - (Finset.univ.filter fun j => D.moving.variation.label j = p).card) :=
  (moving_rank_lower D b).trans (rank_sum_le D.moving.variation b hT p)

variable (hz : IsAlgebraic ℚ (planePoint z).val)

theorem rigidity_of_cusp_bound (b : MeridianCircuit (planePoint z) n)
    (hT : ∀ i, IsNilpotent (D.moving.variation.loopMatrices (classicalLine P) (planePoint z)
      (b.loop i)-1)) (p : ℤ)
    (h : (activeMeridians D.moving.variation b).card *
      (D.s - (Finset.univ.filter fun j => D.moving.variation.label j = p).card) ≤ 2*D.s) :
    Nonempty (V.MovingLoopRealization (smooth P)) ∧
      ∀ (hp : ∀ t ∈ P, IsAlgebraic ℚ t), Fuchsian.ArithmeticConnection V ∧ HasAdjoint hp hz D := by
  have hr := (rank_sum_le D.moving.variation b hT p).trans h
  exact ⟨Fuchsian.Infinitesimal.Equations.Filtered.realization_of_group b hz D hr,
    fun hp => arithmetic_and_adjoint D hp hz b hr⟩

private theorem large_label (a : Fin r → ℤ) (h : (Finset.univ.image a).card ≤ 3) :
    ∃ p, r ≤ 3*(Finset.univ.filter fun j => a j = p).card := by
  let m := fun p => (Finset.univ.filter fun j => a j = p).card
  let S := Finset.univ.image a
  have he : r = ∑ p ∈ S, m p := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_eq_sum_card_image a Finset.univ
  rcases S.eq_empty_or_nonempty with hs|hs
  · simp [hs] at he
    exact ⟨0, by omega⟩
  obtain ⟨p, _, hm⟩ := S.exists_max_image m hs
  refine ⟨p, ?_⟩
  calc
    r = ∑ q ∈ S, m q := he
    _ ≤ ∑ _ ∈ S, m p := Finset.sum_le_sum hm
    _ = S.card * m p := by simp
    _ ≤ 3 * m p := Nat.mul_le_mul_right _ h

theorem rigidity_of_three_active (b : MeridianCircuit (planePoint z) n)
    (hT : ∀ i, IsNilpotent (D.moving.variation.loopMatrices (classicalLine P) (planePoint z)
      (b.loop i)-1))
    (hk : (activeMeridians D.moving.variation b).card ≤ 3)
    (hl : (Finset.univ.image D.moving.variation.label).card ≤ 3) :
    Nonempty (V.MovingLoopRealization (smooth P)) ∧
      ∀ (hp : ∀ t ∈ P, IsAlgebraic ℚ t), Fuchsian.ArithmeticConnection V ∧ HasAdjoint hp hz D := by
  obtain ⟨p, hm⟩ := large_label _ hl
  apply rigidity_of_cusp_bound D hz b hT p
  exact (Nat.mul_le_mul_right _ hk).trans (by omega)

theorem rigidity_of_three_punctures (hk : P.card ≤ 2)
    (hT : ∀ (q : Pole P) g, Meridian (place q) g →
      IsNilpotent (D.moving.variation.loopMatrices (classicalLine P) (planePoint z) g-1))
    (hl : (Finset.univ.image D.moving.variation.label).card ≤ 3) :
    Nonempty (V.MovingLoopRealization (smooth P)) ∧
      ∀ (hp : ∀ t ∈ P, IsAlgebraic ℚ t), Fuchsian.ArithmeticConnection V ∧ HasAdjoint hp hz D := by
  obtain ⟨b⟩ := Scott.exists_meridianCircuit (planePoint z)
  refine rigidity_of_three_active D hz b ?_ ?_ hl
  · intro i
    obtain ⟨q, hq⟩ := pole_of_circuit b i
    exact hT q _ (hq.symm ▸ b.meridian i)
  have h := Finset.card_le_univ (activeMeridians D.moving.variation b)
  rw [Fintype.card_fin] at h
  omega

end
end ZilberPink.GroupRigidity

/-!
## Two Hodge indices on a three-punctured line

The Hodge indices of the moving Lie algebra are differences of
indices of the original variation. Scalar factors in the local
monodromy disappear under conjugation. Both observations allow
the three-puncture criterion to be tested on the original system.
-/

namespace ZilberPink.GroupRigidity

open Matrix Coordinates AffineLine PathCover RiemannCover.Inertia Trace Arithmetic
open PlaneVariation Fuchsian.Physical
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
  (D : V.MonodromySplit (smooth P) z)

private theorem moving_label_difference (i : Fin D.s) :
    ∃ j k, D.moving.variation.label i = V.label j - V.label k := by
  let W := (V.based (smooth P) z).endomorphisms
  let B := D.moving.H z z
  have hd : B.det ≠ 0 := D.moving.basis z z (W.covers z)
  have hm := D.moving.compatible z z (W.covers z)
  have hh : D.E.A.mulVec (B.col i) ∈ piece W.label (W.H z z) (D.moving.label i) :=
    hm.maps_piece hd (W.polarized z z (W.covers z)).basis _ (column_in_piece _ _ i)
  obtain ⟨v, hv, he⟩ := hh
  have hn : v ≠ 0 := by
    intro h
    rw [h, mulVec_zero] at he
    have hb : B.col i = 0 := D.E.injective (he.symm.trans (mulVec_zero _).symm)
    exact hd (det_eq_zero_of_column_eq_zero i (congrFun hb))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
  have he' : W.label j = D.moving.label i := by
    by_contra h
    exact hj (hv j h)
  exact ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, he'.symm⟩

private theorem moving_labels_le_three (h : (Finset.univ.image V.label).card ≤ 2) :
    (Finset.univ.image D.moving.variation.label).card ≤ 3 := by
  let S := Finset.univ.image V.label
  have hm : ∃ p q : ℤ, S ⊆ {p, q} := by
    rcases (show S.card ≤ 2 from h).eq_or_lt with he|he
    · obtain ⟨p, q, _, hp⟩ := Finset.card_eq_two.mp he
      exact ⟨p, q, hp.subset⟩
    obtain ⟨p, hp⟩ := Finset.card_le_one_iff_subset_singleton.mp (by omega : S.card ≤ 1)
    exact ⟨p, p, by simpa using hp⟩
  obtain ⟨p, q, hpq⟩ := hm
  have ha (i) : V.label i = p ∨ V.label i = q := by
    simpa using hpq (Finset.mem_image_of_mem V.label (Finset.mem_univ i))
  have hs : Finset.univ.image D.moving.variation.label ⊆ {0, p-q, q-p} := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, k, he⟩ := moving_label_difference D i
    rcases ha j with hj|hj <;> rcases ha k with hk|hk <;> simp [he, hj, hk]
  exact (Finset.card_le_card hs).trans Finset.card_le_three

private theorem moving_unipotent {g : FundamentalGroup (punctured P) (planePoint z)}
    {c : ℂ} (hc : c ≠ 0) (h : IsNilpotent (c • V.loopMatrices (classicalLine P) (planePoint z) g - 1)) :
    IsNilpotent (D.moving.variation.loopMatrices (classicalLine P) (planePoint z) g - 1) := by
  obtain ⟨u, rfl⟩ := (planeLoops_bijective z).2 g
  rw [planeLoops_matrix] at h ⊢
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  change FundamentalGroup.fromPath (.mk γ) = u at hγ
  subst u
  let T := (V.transportChange γ).l
  let B := (D.moving.variation.transportChange γ).l - 1
  let C := EndHodge.action T - 1
  have hd : T.det ≠ 0 := (V.transportChange γ).det_left_ne_zero
  have hs : (c • T).det ≠ 0 := by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ hc) hd
  have hn := EndHodge.unipotent_action hs h
  rw [EndHodge.action_smul hd hc] at hn
  have he := D.moving.intertwine_transport γ
  rw [Variation.end_transport, V.based_loop] at he
  have he' : D.E.A * B = C * D.E.A := by
    simp only [B, C, T, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, he]
  have ht (n : ℕ) : D.E.A * B^n = C^n * D.E.A := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ←Matrix.mul_assoc, ih, Matrix.mul_assoc, he', ←Matrix.mul_assoc, pow_succ]
  obtain ⟨n, hn⟩ := hn
  change C^n = 0 at hn
  change IsNilpotent B
  refine ⟨n, ?_⟩
  simpa [←Matrix.mul_assoc, hn] using congrArg (fun T => D.E.L * T) (ht n)

theorem rigidity_of_two_indices (hz : IsAlgebraic ℚ (planePoint z).val) (hk : P.card ≤ 2)
    (hT : ∀ (q : Pole P) g, Meridian (place q) g → ∃ c : ℂ, c ≠ 0 ∧
      IsNilpotent (c • V.loopMatrices (classicalLine P) (planePoint z) g - 1))
    (hl : (Finset.univ.image V.label).card ≤ 2) :
    Nonempty (V.MovingLoopRealization (smooth P)) ∧
      ∀ (hp : ∀ t ∈ P, IsAlgebraic ℚ t), Fuchsian.ArithmeticConnection V ∧ HasAdjoint hp hz D := by
  refine rigidity_of_three_punctures D hz hk ?_ (moving_labels_le_three D hl)
  intro q g hg
  obtain ⟨c, hc, ht⟩ := hT q g hg
  exact moving_unipotent D hc ht

end
end ZilberPink.GroupRigidity

/-!
## Arithmetic Lie patches from meridians on one arc

The arc retains the ambient generic group and monodromy Lie algebra.
At its origin the resulting moving system has exactly the returns
of the pulled-back moving system. Thus bounds on those returns
supply the arithmetic connection used in comparing the ambient jets.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open Matrix AffinePrincipal Fuchsian GroupRigidity RiemannCover.Inertia
noncomputable section

private theorem basedEnd_return {P : Finset ℂ} {r s : ℕ} {V : Variation (AffineLine.model P) r}
    {E : IntegralEmbedding (r*r) s} (S : V.endomorphisms.Subsystem E) (o : AffineLine.Space P)
    (g : FundamentalGroup (PathCover.punctured P) (AffineLine.planePoint o)) :
    (basedEnd (B := LineProduct.base P) S o).variation.loopMatrices
        (AffineLine.classicalLine P) (AffineLine.planePoint o) g =
      S.variation.loopMatrices (AffineLine.classicalLine P) (AffineLine.planePoint o) g := by
  obtain ⟨u, rfl⟩ := (AffineLine.planeLoops_bijective o).2 g
  rw [AffineLine.planeLoops_matrix, AffineLine.planeLoops_matrix]
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  change FundamentalGroup.fromPath (.mk γ) = u at hγ
  subst u
  have ht := (basedEnd (B := LineProduct.base P) S o).intertwine_transport γ
  rw [Variation.end_transport, V.based_loop, ←V.end_transport, ←S.intertwine_transport] at ht
  simpa only [←Matrix.mul_assoc, E.LA, Matrix.one_mul] using congrArg (fun T => E.L*T) ht

/-- The circuit is based at zero on an encoding arc centered at one
algebraic point. Its rank test uses the original moving adjoint
restricted to the arc. The resulting Lie patches are centered
at every point of the principal open. -/
theorem moving_atlas_of_meridians (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      PrimeChart.ArithmeticProjection.Algebraic p →
      ∀ (r : ℕ), r ≤ R → ∀ (V : Variation (obj p hp).M r) (z : (obj p hp).X)
      (D : V.MonodromySplit (obj p hp).smooth z) (a : (obj p hp).X),
      (∀ i, IsAlgebraic ℚ ((back p a).val i)) →
      let P := punctures a N
      let o := AffineLine.of 0 (zero_notMem_punctures a N)
      let U := D.moving.variation.pullback (regular_arcMap a N)
      let ρ := U.loopMatrices (AffineLine.classicalLine P) (AffineLine.planePoint o)
      ∀ (n : ℕ) (c : MeridianCircuit (AffineLine.planePoint o) n),
      (∑ i, (ρ (c.loop i) - 1).rank ≤ 2*D.s) ∨
        ((∀ i, IsNilpotent (ρ (c.loop i) - 1)) ∧ ∃ q : ℤ,
          (activeMeridians U c).card * (D.s - (Finset.univ.filter fun j => U.label j = q).card) ≤ 2*D.s) →
      Nonempty (ArithmeticLieAtlas (hp := hp) D.moving.variation (D.E.adjointMap ℂ)) := by
  obtain ⟨N, hN, hu⟩ := uniform_order ((R+R)*(R+R)) b
  refine ⟨N, hN, ?_⟩
  intro d p hp hb ha r hr V z D a hx P o U ρ n c h
  have hs : ∑ i, (ρ (c.loop i) - 1).rank ≤ 2*D.s := by
    rcases h with h | ⟨hT, q, hq⟩
    · exact h
    exact (rank_sum_le U c hT q).trans hq
  let W := V.based (obj p hp).smooth z
  let hf := regular_arcMap a N
  have hr' : r ≤ R + R := by omega
  have ht := hu _ (Nat.mul_le_mul hr' hr') W.endomorphisms.label _ hb
  have hk := hu _ (Nat.mul_le_mul (Nat.add_le_add hr hr) (Nat.add_le_add hr hr))
    (W.frozenPair a).endomorphisms.label _ hb
  have he : arcMap a N o = a := arcMap_zero a N _
  have hg := genericGroup_arc W a ht
  have hm := W.monodromy_eq_of_frozenPair (A := LineProduct.base P) (B := obj p hp) hf o
  rw [he] at hm
  have hmon := hm (genericGroup_arc (W.frozenPair a) a hk)
  have hg' : (W.pullback hf).genericGroup o = W.genericGroup (arcMap a N o) := by rw [he]; exact hg
  have hm' : lieSpace ((W.pullback hf).rational_algebraicMonodromy o) =
      lieSpace (W.rational_algebraicMonodromy (arcMap a N o)) := by rw [he]; exact hmon
  let S := pullEnd (A := LineProduct.base P) (B := obj p hp) D.moving hf
  let T := pullSplit (A := LineProduct.base P) (B := obj p hp) hf D o hg' hm'
  let τ : Fin n → Mat D.s := fun i => T.moving.variation.loopMatrices
    (AffineLine.classicalLine P) (AffineLine.planePoint o) (c.loop i)
  have hy (i) : τ i = ρ (c.loop i) := basedEnd_return S o (c.loop i)
  have hτ : ∑ i, (τ i - 1).rank ≤ 2*D.s := by simpa only [hy] using hs
  have hP := algebraic_punctures a N hx ha
  have hc : ArithmeticConnection U := by
    apply (pullSplit_connection (B := obj p hp) hf D o hg' hm').mp
    apply (ArithmeticConnection.iff_moving T hP).mp
    exact arithmeticConnection c T hP isAlgebraic_zero hτ
  have hd : D.s ≤ r*r := (obj p hp).moving_rank_le V.asWeighted D
  obtain ⟨C, F, hF, hj, hi⟩ := moving_arc_of_retained D a hg hmon
    (hu _ (hd.trans (Nat.mul_le_mul hr' hr')) _ _ hb) hP hc
  exact (moving_comparison_iff_atlas D).mp (comparesWith_of_jets hF hx hj D.flat_bracket hi)

end
end ZilberPink.Coordinates.FlagJets.Recenter
