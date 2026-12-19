import ZilberPink.DyadicIndexHeight

/-!
# Constructing the two marker predicates from uniform detection

When invariant detection holds at every admissible scale,
one may use the same predicate for both markers. In the
long-character case the thickened adapted space is stable.
The small-character obstruction then follows directly in
adapted coordinates. This constructs abstract marker laws.
-/

namespace ZilberPink.DyadicOrbit.SubspaceDetection

open Filter ShortRows
noncomputable section
local notation "R" => ℤ_[2]

variable {q : ℕ}

private theorem exposed_character {F : Frame q} {J : Finset (Fin q)} {s h : ℕ} (hs : 0 < s) (hh : s ≤ h)
    {D U : Submodule R (Space q)} {f : ZVec q} (hu : U ≤ thick (F.space J) h)
    (hd : D.map (test f) ≤ multiples R h) (he : U.map (test f) = multiples R (h-s)) :
    F.Character (F.intrinsic f) J D h := by
  refine ⟨?_,fun x hx => ?_⟩
  · by_contra! hn
    have ht : F.space J ≤ (test f).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      change test f (column (F.vec j)) = 0
      rw [test_column,show dotProduct f (F.vec j) = 0 from hn j hj,Int.cast_zero]
    have hw : multiples R (h-s) ≤ multiples R h := by
      rw [← he]
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨v,hv,y,hy,hxy⟩ := Submodule.mem_sup.mp (hu hx)
      rw [← hxy,map_add,show test f v = 0 from ht hv,zero_add]
      exact map_multiples _ hy
    obtain ⟨u,hu'⟩ := hw (show (2:R)^(h-s) ∈ multiples R (h-s) from ⟨1,mul_one _⟩)
    have hv : (2:R)^h ∣ (↑((2:ℤ)^(h-s)):R) := by rw [Int.cast_pow,Int.cast_ofNat]; exact ⟨u,hu'.symm⟩
    have ha : 2^h ∣ (2:ℕ)^(h-s) := by simpa using Int.natAbs_dvd_natAbs.mpr ((PadicInt.pow_p_dvd_int_iff _ _).mp hv)
    have hb := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (pow_pos (by decide) (h-s)) ha)
    omega
  rw [Frame.test_intrinsic]
  exact hd ⟨x,hx,rfl⟩

theorem marker_of_uniform_detection {Γ : ℕ → Type} [∀ i, Group (Γ i)] {A : ∀ i, Action (Γ i) (Space q)}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ}
    (ha : ∀ (w m : ℕ → ℕ) (N : ℕ), 0 < N → Tendsto w (I : Filter ℕ) atTop →
      (∀ᶠ i in (I : Filter ℕ), u i ≤ (w i)^N) → InvariantDetection I w m A) :
    MarkerComparison I u A := by
  intro F J _
  refine ⟨1,0,?_⟩
  intro s h N hs hb hF Δ T g hD _
  let w := fun i => parameter q (s i)
  have hh : ∀ᶠ i in (I : Filter ℕ), 0 < s i ∧ s i ≤ h i :=
    ((hs.eventually (eventually_gt_atTop 0)).and hb).mono (fun _ hi => ⟨hi.1,by simpa using hi.2.2.1⟩)
  have hn : 0 < N := by
    obtain ⟨i,hi,hj⟩ := (hh.and hb).exists
    by_contra! hN
    rw [Nat.eq_zero_of_le_zero hN,zero_mul] at hj
    omega
  have hw : Tendsto w (I : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [hs.eventually (eventually_ge_atTop b)] with i hi
    exact (hi.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by omega)))
  let hot := ∀ᶠ i in (I : Filter ℕ), ∀ f, (F i).Character f (J i) (Δ i) (h i) → w i < maxHeight f
  let P := fun X : Subgroups q => hot ∧ (∀ᶠ i in (I : Filter ℕ), X i ≤ thick ((F i).space (J i)) (h i))
  refine ⟨⟨P,P,?_,?_,?_,?_⟩⟩
  · intro X Y he hy
    exact ⟨hy.1,(he.and hy.2).mono fun _ hi => hi.1.2.trans hi.2⟩
  · intro he
    exact ⟨by simpa only [pow_one] using he,Eventually.of_forall fun _ => le_rfl⟩
  · rintro ⟨ht,hte⟩
    have hi := ha w h N hn hw (hb.mono fun _ hv => hv.1)
    have hl : LongCharacters I w h F J Δ := ⟨1,by decide,by simpa only [pow_one] using ht⟩
    refine ⟨ht,?_⟩
    filter_upwards [hi F J Δ hF hD hl,hte] with i hsi hti
    have he := moved_thick (A i) (g i) ((F i).space (J i)) (h i)
    rw [moved_eq _ _ _ hsi] at he
    rw [← he]
    exact Submodule.map_mono hti
  intro f X hf hx hp
  obtain ⟨i,hhi,hxi,hpi,hti,hbi⟩ := (hh.and (hx.and (hp.2.and (hp.1.and ((hf.mul hF) 1))))).exists
  rw [pow_one] at hbi
  have he := exposed_character hhi.1 hhi.2 hpi hxi.2.1 hxi.2.2
  exact (hti _ he).not_ge (((F i).intrinsic_bound (f i)).trans hbi)

end
end ZilberPink.DyadicOrbit.SubspaceDetection

namespace ZilberPink.Coordinates.Variation

open Filter DyadicOrbit.MatrixRows DyadicOrbit.SubspaceDetection
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X}

theorem markers_of_marked_height (s : ∀ i, V.GenericMark z (Z i))
    (hb : Subpower I (fun i => (s i).height) u) (d : ℕ) :
    MarkerComparison I u (fun i => coefficientAction (PadicLie.representation (s i).dyadic) d) := by
  apply marker_of_uniform_detection
  intro w m N hn hw hu
  exact detection_of_marked_height s hw (subpower_of_polynomial hb hn hu) d m

theorem DetectedMarkings.compared (h : V.DetectedMarkings z I u Z)
    (hu : Tendsto u (I : Filter ℕ) atTop) : V.ComparedMarkings z I u Z := by
  obtain ⟨s,hs⟩ := h.marked_height hu
  exact comparedMarkings_of_local_group s (fun i => (s i).dyadic)
    (Eventually.of_forall fun i => ⟨le_rfl,by simp⟩) (markers_of_marked_height s hs _)

theorem hasHeightComparison_iff_detection (V : Variation M r) :
    V.HasHeightComparison ↔ V.HasHeightDetection := by
  refine ⟨HasHeightComparison.detection,?_⟩
  rintro ⟨z,h⟩
  exact ⟨z,fun I u Z hi hu he hc => (h I u Z hi hu he hc).compared hu⟩

theorem hasHeightComparison_iff_marked_height (V : Variation M r) :
    V.HasHeightComparison ↔ V.PolynomialMarkedHeight :=
  V.hasHeightComparison_iff_detection.trans (V.hasHeightDetection_iff_localGroup.trans
    V.hasLocalGroupDetection_iff_marked_height)

end
end ZilberPink.Coordinates.Variation
