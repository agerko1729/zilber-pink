import ZilberPink.HeckeRatio.Meromorphic

/-!
# Uniform estimates from meromorphic branches of an algebraic curve

Suppose an increasing family of sets covers each meromorphic
branch near its puncture. One member then covers the entire
curve. We work over the punctured line on a dense smooth part
and include the finitely many omitted points.
-/

namespace ZilberPink.Coordinates.BranchBounds

open Set Filter ProjectiveModel CurveProjection.LinePatches
open scoped Topology
noncomputable section

variable {A : ModelObj} {S : ℕ → Set A.X} {Z : Subvariety A.X}
    (hs : Monotone S) (hp : ∀ x : A.X, ∃ k, x ∈ S k)
    (he : ∀ g : ℂ → A.X, (∀ t, g t ∈ (Z : Set A.X)) → A.M.MeromorphicCurveAt g 0 →
      ∃ k, ∀ᶠ t in 𝓝[≠] (0:ℂ), g t ∈ S k)

include hs hp in
private theorem of_finite {E : Set A.X} (h : E.Finite) : ∃ k, E ⊆ S k := by
  choose k hk using hp
  obtain ⟨b,hb⟩ := (h.image k).bddAbove
  exact ⟨b,fun x hx => hs (hb ⟨x,hx,rfl⟩) (hk x)⟩

include hs hp he

private theorem projected {B : ModelObj} {F : Finset ℂ} (G : B.M.CurveProjection F)
    {f : B.X → A.X} (hf : B.M.RegularInCharts A.M f) (hz : ∀ x, f x ∈ (Z : Set A.X)) :
    ∃ k, ∀ x, f x ∈ S k := by
  classical
  have local_bound (x : Para) : ∃ k, ∀ᶠ u in 𝓝 x, ∀ y : B.X,
      AffineLine.coord (G.f y) = coordinate u.1 u.2.val → f y ∈ S k := by
    have hm : MeromorphicAt (coordinate x.1) x.2.val := by
      cases x.1
      · exact MeromorphicAt.id _
      exact (MeromorphicAt.id _).inv
    obtain ⟨I,hI,H,hH,_,h⟩ := G.exists_meromorphic_branches hm (coordinate_generic F x.1 x.2.val)
    letI := hI
    choose d hd using fun i => he (f ∘ H i) (fun t => hz _) (hf.meromorphicCurveAt (hH i))
    obtain ⟨m,hm⟩ := Finite.exists_le d
    obtain ⟨n,hn⟩ := of_finite hs hp ((G.finite_fiber (coordinate x.1 x.2.val)).image f)
    refine ⟨max m n,?_⟩
    have hU := eventually_nhdsWithin_iff.mp (h _ (eventually_all.mpr hd))
    have hb : ∀ᶠ u in 𝓝 x, u.1 = x.1 := (continuous_fst.tendsto x).eventually (show ∀ᶠ i in 𝓝 x.1, i = x.1 by simp)
    have ht : Continuous (fun u : Para => u.2.val) := continuous_subtype_val.comp continuous_snd
    filter_upwards [hb,(ht.tendsto x).eventually hU] with u hu hU y hy
    rw [hu] at hy
    by_cases hh : u.2.val = x.2.val
    · rw [hh] at hy
      exact hs (le_max_right ..) (hn ⟨y,hy,rfl⟩)
    obtain ⟨i,z,hz,rfl⟩ := hU hh y hy
    exact hs ((hm i).trans (le_max_left ..)) (hz i)
  choose k hk using local_bound
  let W := fun x : Para => {u : Para | ∀ y : B.X, AffineLine.coord (G.f y) = coordinate u.1 u.2.val →
    f y ∈ S (k x)}
  obtain ⟨T,_,hT⟩ := isCompact_univ.elim_nhds_subcover W (fun t _ => hk t)
  refine ⟨T.sup k,fun y => ?_⟩
  obtain ⟨x,hx⟩ := parameter_surjective (AffineLine.coord (G.f y))
  obtain ⟨u,hu,hw⟩ := mem_iUnion₂.mp (hT (mem_univ x))
  exact hs (Finset.le_sup hu) (hw y hx.symm)

theorem curve (hd : sdim Z ≤ 1) : ∃ k, (Z : Set A.X) ⊆ S k := by
  obtain ⟨P⟩ := A.exists_smoothPiece Z
  have hz (t : P.B.X) : P.val t ∈ (Z : Set A.X) := (P.range_val.subset (mem_range_self t)).2
  have hm : sdim (whole P.B.X) ≤ 1 := by
    rw [←P.regular.sdim_imageClosure_eq_of_injOn _ P.embedding.injective.injOn]
    exact ((sdim_strictMono A.smooth.1).monotone
      (show P.regular.imageClosure _ ≤ Z from closure_minimal (image_subset_iff.mpr (fun t _ => hz t)) Z.isClosed)).trans hd
  have ha : ∃ k, ∀ t, P.val t ∈ S k := by
    rcases subsingleton_or_nontrivial P.B.X with h|h
    · letI := h
      obtain ⟨k,hk⟩ := of_finite hs hp ((finite_univ : (univ : Set P.B.X).Finite).image P.val)
      exact ⟨k,fun t => hk ⟨t,mem_univ _,rfl⟩⟩
    letI := h
    obtain ⟨U,hi,hl,_⟩ := P.B.M.exists_embedded_surjective_curve P.B.smooth
    obtain ⟨m,h₁⟩ := projected hs hp he U.proj (P.regular.comp U.regular) (fun _ => hz _)
    obtain ⟨n,h₂⟩ := of_finite hs hp ((SurjectiveCurve.cofinite_of_embedding P.B.M U hm hi.injective hl).image P.val)
    refine ⟨max m n,fun t => ?_⟩
    by_cases ht : t ∈ range U.f
    · obtain ⟨u,rfl⟩ := ht
      exact hs (le_max_left ..) (h₁ u)
    exact hs (le_max_right ..) (h₂ ⟨t,ht,rfl⟩)
  have hc : ((Z : Set A.X) ∩ P.Uᶜ).Finite := by
    apply A.M.finite_proper_curve hd (Z.isClosed.inter P.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨x,hx,hy⟩ := P.nonempty
    exact fun he => (he hy).2 hx
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := of_finite hs hp hc
  refine ⟨max m n,fun x hx => ?_⟩
  by_cases hu : x ∈ P.U
  · obtain ⟨t,rfl⟩ := P.range_val.symm.subset ⟨hu,hx⟩
    exact hs (le_max_left ..) (hm t)
  exact hs (le_max_right ..) (hn ⟨hx,hu⟩)

end
end ZilberPink.Coordinates.BranchBounds

/-!
# Comparing meromorphic pole orders

Comparability along a sequence tending to the puncture suffices.
The two functions need not be comparable away from that sequence.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set
open scoped Topology
noncomputable section

variable {X Y : ℂ → ℂ} {n m : ℕ} {a b : ℂ} {C D : ℝ}

theorem bounded_or_pole (h : MeromorphicAt X 0) :
    (∃ L : ℝ, ∀ᶠ r in edge, ‖X r‖ ≤ L) ∨ ∃ n a, HasPole X n a := by
  by_cases ho : meromorphicOrderAt X 0 < 0
  · right
    lift meromorphicOrderAt X 0 to ℤ using ne_top_of_lt ho with k hk
    have hk' : k < 0 := by exact_mod_cast ho
    let n := (-k).toNat
    have h₁ : 0 < n := by unfold n;omega
    have h₂ : -(n:ℤ) = k := by unfold n;omega
    exact ⟨n,_,(hasPole_iff h₁).mpr ⟨h,by rw [h₂,hk],rfl⟩⟩
  obtain ⟨v,hv⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg h (le_of_not_gt ho)
  exact Or.inl ⟨‖v‖+1,hv.norm.eventually (ge_mem_nhds (lt_add_one _))⟩

theorem HasPole.unit_limit (hx : HasPole X n a) :
    Tendsto (fun r => ‖X r‖*‖r‖^n) edge (𝓝 ‖a‖) := by
  obtain ⟨_,_,E,hE,rfl,he⟩ := hx
  refine (hE.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [he] with r hr
  rw [hr,norm_mul,norm_pow]

theorem HasPole.order_le (hx : HasPole X n a) (hy : HasPole Y m b)
    (h : ∃ᶠ r in edge, ‖X r‖ ≤ C*max ‖Y r‖ 1) : n ≤ m := by
  by_contra! hn
  have hz : Tendsto (fun r : ℂ => ‖r‖^(n-m)) edge (𝓝 0) := by
    simpa only [norm_zero,zero_pow (Nat.sub_pos_of_lt hn).ne'] using
      ((continuous_norm.tendsto (0:ℂ)).mono_left (show edge ≤ 𝓝 0 from nhdsWithin_le_nhds)).pow (n-m)
  have he : Tendsto (fun r => C*‖Y r‖*‖r‖^n) edge (𝓝 0) := by
    simpa only [mul_zero,mul_assoc,←pow_add,Nat.add_sub_of_le hn.le] using
      ((hy.unit_limit.const_mul C).mul hz)
  apply (norm_pos_iff.mpr hx.2.1).not_ge
  apply le_of_tendsto_of_tendsto_of_frequently hx.unit_limit he
  refine (h.and_eventually (hy.large.eventually (eventually_ge_atTop 1))).mono fun r h => ?_
  obtain ⟨h,h'⟩ := h
  rw [max_eq_left h'] at h
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem HasPole.transfer (hx : HasPole X n a) (hy : MeromorphicAt Y 0)
    (h : ∃ᶠ r in edge, ‖X r‖ ≤ C*max ‖Y r‖ 1 ∧ ‖Y r‖ ≤ D*max ‖X r‖ 1) :
    ∃ b, HasPole Y n b := by
  rcases bounded_or_pole hy with ⟨L,hL⟩|⟨m,b,hb⟩
  · obtain ⟨r,hh,hl,hg⟩ := (h.and_eventually (hL.and
      (hx.large.eventually (eventually_gt_atTop (|C| * max L 1))))).exists
    exact (hg.not_ge (hh.1.trans (mul_le_mul (le_abs_self C) (max_le_max_right 1 hl)
      (by positivity) (abs_nonneg _)))).elim
  have he := (hx.order_le hb (h.mono fun _ h => h.1)).antisymm (hb.order_le hx (h.mono fun _ h => h.2))
  exact ⟨b,he.symm ▸ hb⟩

end
end ZilberPink.Legendre.CM.Node.Pole

/-!
# Comparable modular invariants on a curve

At a noncompact end visited by comparable pairs, a pole of the
first invariant forces one of the same order for the second.
We apply the local separation estimate to ordinary off-diagonal
matches and obtain uniform constants over the entire curve.
-/

namespace ZilberPink.Legendre.CM.Node.Pole

open Filter Set Coordinates ModelObj TriangleCusp
open scoped Topology
noncomputable section

def cost (K : IntermediateField ℚ ℂ) (N : ℕ) := (Module.finrank ℚ K : ℝ)*(1+Real.log N)

theorem cost_one (K : IntermediateField ℚ ℂ) [NumberField K] {N : ℕ} (hN : 0 < N) :
    1 ≤ cost K N :=
  one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr Module.finrank_pos)
    (le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr hN)))

def MultiplierBound (B : ℕ) (M : ℝ) (N : ℕ) (x y : ℂ) : Prop :=
  ∀ (A : MatZ) (z : ℂ), A.det = N → 0 < z.im → x = Delta.J z → y = Delta.J (frac A z) →
    let u := (N:ℂ)^12*slash A z
    IsIntegral ℤ ((B:ℂ)*u) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12

def Estimate (B : ℕ) (M : ℝ) (k : ℕ) (x y : ℂ) : Prop :=
  ∀ (N : ℕ), 0 < N → Correspondence N (x+768) (y+768) → x+768 ∉ Andre.singular →
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K], x ∈ K → y ∈ K → MultiplierBound B M N x y →
    Real.log (max ‖x‖ 1) ≤ k*(cost K N)^k

variable {B k l : ℕ} {M : ℝ} {x y : ℂ}

theorem Estimate.mono (h : Estimate B M k x y) (hk : k ≤ l) : Estimate B M l x y := by
  intro N hn hm ho K _ hx hy hM
  have hs := cost_one K hn
  exact (h N hn hm ho K hx hy hM).trans (mul_le_mul (Nat.cast_le.mpr hk)
    (pow_le_pow_right₀ hs hk) (pow_nonneg (zero_le_one.trans hs) _) (Nat.cast_nonneg _))

theorem estimate_bounded (L : ℝ) : ∃ k : ℕ, ∀ x y : ℂ, ‖x‖ ≤ L → Estimate B M k x y := by
  obtain ⟨k,hk⟩ := exists_nat_ge (max L 1)
  refine ⟨k,fun x y h N hn _ _ K _ _ _ _ => ?_⟩
  exact (Real.log_le_self (zero_le_one.trans (le_max_right ..))).trans
    (((max_le_max_right 1 h).trans hk).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (cost_one K hn))))

variable {Z : Subvariety (target 2).X} {X Y : ℂ → ℂ}

private theorem at_pole (hb : 0 < B) {n : ℕ} {a b : ℂ}
    (hx : HasPole X n a) (hy : HasPole Y n b)
    (hd : sdim Z ≤ 1) (hm : ∀ᶠ r in edge, into ![X r+768,Y r+768] ∈ (Z : Set _))
    (hn : ¬∀ᶠ r in edge, X r = Y r) :
    ∃ k, ∀ᶠ r in edge, Estimate B M k (X r) (Y r) := by
  obtain ⟨C,e,hC,h⟩ := hx.ordinary hy hd hm hn M hb
  obtain ⟨L,hL,hg⟩ := hx.growth
  obtain ⟨k,hk⟩ := exists_nat_ge (L+n*C)
  refine ⟨max e k,?_⟩
  filter_upwards [h,hg,hx.large.eventually (eventually_ge_atTop 1)] with r h hg hl
  intro N hn hm ho K _ hx hy hM
  rw [max_eq_left hl]
  have hs := cost_one K hn
  have he : Real.log ‖r⁻¹‖ ≤ C*(cost K N)^e := h N hn hm ho K hx hy hM
  calc
    _ ≤ L+n*Real.log ‖r⁻¹‖ := hg
    _ ≤ (L+n*C)*(cost K N)^e := by
      rw [add_mul,mul_assoc]
      exact add_le_add (le_mul_of_one_le_right hL (one_le_pow₀ hs))
        (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    _ ≤ _ := mul_le_mul (hk.trans (Nat.cast_le.mpr (le_max_right ..)))
      (pow_le_pow_right₀ hs (le_max_left ..)) (pow_nonneg (zero_le_one.trans hs) _) (Nat.cast_nonneg _)

def shifted (w : (target 2).X) (i : Fin 2) := (AffinePrincipal.back 1 w).val i - 768

theorem shifted_into (x y : ℂ) : shifted (into ![x+768,y+768]) = ![x,y] := by
  ext i;fin_cases i <;> simp [shifted,into]

theorem into_shifted (w : (target 2).X) : into ![shifted w 0+768,shifted w 1+768] = w := by
  have he : ![shifted w 0+768,shifted w 1+768] = (AffinePrincipal.back 1 w).val := by
    ext i;fin_cases i <;> simp [shifted]
  rw [he]
  exact AffinePrincipal.into_back _ _

theorem comparable_archimedean (hd : sdim Z ≤ 1) (hb : 0 < B) (M L D : ℝ) :
    ∃ k, ∀ x y : ℂ, into ![x+768,y+768] ∈ (Z : Set _) → x ≠ y →
      ‖x‖ ≤ L*max ‖y‖ 1 → ‖y‖ ≤ D*max ‖x‖ 1 → Estimate B M k x y := by
  let good := fun x y : ℂ => x ≠ y ∧ ‖x‖ ≤ L*max ‖y‖ 1 ∧ ‖y‖ ≤ D*max ‖x‖ 1
  let S := fun k => {w | good (shifted w 0) (shifted w 1) → Estimate B M k (shifted w 0) (shifted w 1)}
  have hm : Monotone S := fun i j h w hw he => (hw he).mono h
  have hp (w : (target 2).X) : ∃ k, w ∈ S k := by
    obtain ⟨k,h⟩ := estimate_bounded (B:=B) (M:=M) ‖shifted w 0‖
    exact ⟨k,fun _ => h _ _ le_rfl⟩
  have he (g : ℂ → (target 2).X) (hz : ∀ t, g t ∈ (Z : Set _))
      (hg : (target 2).M.MeromorphicCurveAt g 0) : ∃ k, ∀ᶠ t in edge, g t ∈ S k := by
    let u := fun i t => shifted (g t) i
    have hu (i : Fin 2) : MeromorphicAt (u i) 0 :=
      (hg.chart (0:Fin 3) i.succ).sub (MeromorphicAt.const _ _)
    by_cases h : ∃ᶠ r in edge, good (u 0 r) (u 1 r)
    swap
    · exact ⟨0,(not_frequently.mp h).mono fun _ hh hg => (hh hg).elim⟩
    rcases bounded_or_pole (hu 0) with ⟨T,hT⟩|⟨n,a,ha⟩
    · obtain ⟨k,h⟩ := estimate_bounded (B:=B) (M:=M) T
      exact ⟨k,hT.mono fun _ ht _ => h _ _ ht⟩
    obtain ⟨b,hb'⟩ := ha.transfer (hu 1) (h.mono fun _ h => h.2)
    have ht : ∀ᶠ r in edge, into ![u 0 r+768,u 1 r+768] ∈ (Z : Set _) := .of_forall fun r => by
      unfold u
      rw [into_shifted]
      exact hz r
    obtain ⟨k,hk⟩ := at_pole (M:=M) hb ha hb' hd ht (fun he => h (he.mono fun _ he hg => hg.1 he))
    exact ⟨k,hk.mono fun _ h _ => h⟩
  obtain ⟨k,hk⟩ := BranchBounds.curve (A:=target 2) hm hp he hd
  refine ⟨k,fun x y h hn h₁ h₂ => ?_⟩
  have hh := hk h
  change good _ _ → Estimate _ _ _ _ _ at hh
  rw [shifted_into] at hh
  exact hh ⟨hn,h₁,h₂⟩

end
end ZilberPink.Legendre.CM.Node.Pole
