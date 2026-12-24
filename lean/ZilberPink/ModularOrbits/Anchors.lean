import ZilberPink.ModularOrbits.Conjugates
import ZilberPink.ModularOrbits.Cusp
import ZilberPink.NorthcottBound

/-!
# Conjugates of CM parameters and parameters isogenous to algebraic anchors

We keep the parameter and its modular invariant together in one tuple.
The parameter distinguishes conjugates even when their invariants agree.
Fixing finitely many complex coefficients retains a uniform proportion
of the conjugates, and the absolute height controls the upper tail.
-/

namespace ZilberPink.Legendre.HeckeExcess.AlgebraicAnchor
open Set Coordinates ConjugateCount IncidenceCount IsogenyHeight CM
open private coord_degree from ZilberPink.ModularOrbits.Counting
open private tuple_cost from ZilberPink.ModularOrbits.Witnesses
open private parameter_le from ZilberPink.CompactCounts.Invariants
open scoped NumberField
noncomputable section

def Eligible (A : Finset ℂ) (x : ℂ) : Prop :=
  x ∉ twice ∧ (x ∈ exceptional ∨ ∃ a ∈ A, PeriodMatch a x)

variable {A : Finset ℂ} (hA : ∀ a ∈ A, a ∉ twice ∧ IsAlgebraic ℚ a)

private def pair (x : ℂ) : Vec 2 := ![x,jInvariant x]

private theorem pair_inj : Function.Injective pair := fun _ _ h => congrFun h 0

private theorem pair_map (σ : ℂ ≃+* ℂ) (x : ℂ) : σ ∘ pair x = pair (σ x) := by
  funext i
  fin_cases i
  · rfl
  exact map_jInvariant σ x

private theorem pair_height {x H} (hx : x ∉ twice) (ha : IsAlgebraic ℚ x)
    (hh : HeightAtMost (minpoly ℚ (jInvariant x)) H) :
    coordinateHeights (pair x) (H+12) := by
  intro i
  fin_cases i
  swap
  · exact ⟨invariant_algebraic ha,hh.mono (by linarith)⟩
  let L := IntermediateField.adjoin ℚ {x}
  have : FiniteDimensional ℚ L := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  have : NumberField L := NumberField.of_module_finite ℚ L
  let u : L := ⟨x,IntermediateField.subset_adjoin ℚ _ (mem_singleton _)⟩
  let σ := algebraMap L ℂ
  have hn : σ u ≠ 0 ∧ σ u ≠ 1 := by
    change x ≠ 0 ∧ x ≠ 1
    simpa [twice] using hx
  let j := 256*(1-u+u^2)^3 / (u^2*(1-u)^2)
  have he : σ j = jInvariant x := by
    simp only [j,map_div₀,map_mul,map_ofNat,map_pow,map_add,map_sub,map_one]
    rfl
  have hj := invariant_algebraic ha
  rw [← he] at hh hj
  have hb : Height.logHeight₁ j ≤ H * Module.finrank ℚ L := by
    rw [← div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos)]
    exact hh.root (minpoly.irreducible hj.isIntegral) (isRoot_of_eval j (minpoly.aeval ℚ (σ j)))
  refine ⟨ha,L,inferInstance,inferInstance,u,isRoot_of_eval u (minpoly.aeval ℚ (σ u)),?_⟩
  change Height.logHeight₁ u / (Module.finrank ℚ L : ℝ) ≤ H+12
  rw [div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),add_mul]
  exact (parameter_le u ((map_ne_zero σ).mp hn.1) (fun e => hn.2 (e ▸ map_one σ))).trans
    (add_le_add_left hb _)

include hA

private theorem heights {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x}, Eligible A x →
      coordinateHeights (pair x) (C*(coordinateDegree (pair x):ℝ)^ε) := by
  classical
  have ha : ∀ y ∈ A.image jInvariant, IsAlgebraic ℚ y := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    exact invariant_algebraic (hA a ha).2
  obtain ⟨C,hC,h⟩ := cmHeckeOrbits_height ha he
  refine ⟨C+12,by linarith,fun {x} hx => ?_⟩
  have hy : jInvariant x ∈ cmHeckeOrbits (A.image jInvariant) := by
    rcases hx.2 with hi | ⟨a,ha,hi⟩
    · exact .inl (Andre.singular_eq.symm ▸ mem_image_of_mem _ hi)
    exact .inr ⟨_,Finset.mem_image_of_mem _ ha,(periodMatch_iff_correspondence (hA a ha).1 hx.1).mp hi⟩
  obtain ⟨hj,hb⟩ := h _ hy
  have hp := pair_height hx.1 (ModularDescent.algebraic_preimage hx.1 (fun σ => σ.fix hj)) hb
  have hd := coord_degree (fun i => (hp i).1) 1
  have hu := Real.one_le_rpow (Nat.one_le_cast.mpr hp.degree_pos) he.le
  intro i
  refine ⟨(hp i).1,(hp i).2.mono ?_⟩
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hd) he.le) hC) (by linarith)

theorem algebraic {x} (hx : Eligible A x) : IsAlgebraic ℚ x := by
  obtain ⟨_,_,h⟩ := heights hA zero_lt_one
  exact (h hx 0).1

theorem finite_orbit (S : Finset ℂ) {x} (hx : Eligible A x) : (scalarOrbit S x).Finite := by
  obtain ⟨_,_,h⟩ := heights hA zero_lt_one
  obtain ⟨F,_,hf,_⟩ := tuple_embeddings (h hx)
  refine (F.finite_toSet.preimage pair_inj.injOn).subset ?_
  rintro _ ⟨σ,_,rfl⟩
  exact (hf _).mpr ⟨σ,pair_map σ x⟩

private theorem estimates (S : Finset ℂ) {ε : ℝ} (he : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧ ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) {x}, Eligible A x →
      (scalarOrbit S x).ncard ≤ D → 0 < D ∧
        coordinateDegree (pair x) ≤ M*(scalarOrbit S x).ncard ∧
        coordinateHeights (pair x) (C*(D:ℝ)^ε) := by
  classical
  obtain ⟨δ,hδ,hb⟩ := bounded_tuples S
  obtain ⟨M,hm⟩ := exists_nat_ge δ⁻¹
  have hM : 0 < M := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hm)
  obtain ⟨C,hC,h⟩ := heights hA he
  refine ⟨M,hM,C*(M:ℝ)^ε,by positivity,fun D {x} hx hD => ?_⟩
  have hv := h hx
  obtain ⟨E,hE,hσ⟩ := hb hv
  have hs : (E : Set (Vec 2)) ⊆ pair '' scalarOrbit S x := by
    intro u hu
    obtain ⟨_,σ,hσ,rfl⟩ := hσ u hu
    exact ⟨σ x,⟨σ,hσ,rfl⟩,(pair_map σ x).symm⟩
  have hc := ncard_le_ncard hs ((finite_orbit hA S hx).image pair)
  rw [ncard_coe_finset,pair_inj.injOn.ncard_image] at hc
  have hd : coordinateDegree (pair x) ≤ M*(scalarOrbit S x).ncard := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    exact ((le_inv_mul_iff₀ hδ).mpr (hE.trans (Nat.cast_le.mpr hc))).trans
      (mul_le_mul_of_nonneg_right hm (by positivity))
  have hu := hd.trans (Nat.mul_le_mul_left M hD)
  have hpos : 0 < D := by
    by_contra! ht
    have := hv.degree_pos
    simp only [Nat.eq_zero_of_le_zero ht,mul_zero] at hu
    omega
  refine ⟨hpos,hd,fun i => ⟨(hv i).1,(hv i).2.mono ?_⟩⟩
  rw [mul_assoc,← Real.mul_rpow (by positivity) (by positivity),← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hu) he.le) hC.le

private theorem costs (S : Finset ℂ) :
    ∃ C e : ℕ, ∀ (D : ℕ) {x}, Eligible A x → (scalarOrbit S x).ncard ≤ D →
      2 ≤ C*D^e ∧ Cost x (C*D^e) := by
  obtain ⟨M,hM,C,hC,h⟩ := estimates hA S zero_lt_one
  obtain ⟨t,ht⟩ := tuple_cost C
  refine ⟨(2+M)^(t+1),t+1,fun D {x} hx hD => ?_⟩
  obtain ⟨hp,hd,hv⟩ := h D hx hD
  have hh : coordinateHeights (pair x) (C*(M*D:ℕ)) := by
    rw [Real.rpow_one] at hv
    exact fun i => ⟨(hv i).1,(hv i).2.mono (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left D hM)) hC.le)⟩
  have hk := ht (hd.trans (Nat.mul_le_mul_left M hD)) hh 0
  have hb : (2+M*D)^(t+1) ≤ (2+M)^(t+1)*D^(t+1) := by
    rw [← mul_pow,add_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have hl : 2 ≤ 2+M*D := by omega
  exact ⟨(hl.trans (Nat.le_self_pow (by omega) _)).trans hb,
    hk.mono ((Nat.pow_le_pow_right (by omega) (by omega)).trans hb)⟩

theorem indices (S : Finset ℂ) :
    ∃ C e : ℕ, ∀ (D : ℕ) {x y}, Eligible A x → Eligible A y →
      (scalarOrbit S x).ncard ≤ D → (scalarOrbit S y).ncard ≤ D →
        (x ∈ exceptional → discIndex x ≤ C*D^e) ∧ matchIndex x y ≤ C*D^e := by
  obtain ⟨C,e,h⟩ := costs hA S
  obtain ⟨N,hN⟩ := determinantBound_iff_all.mp determinantBound
  obtain ⟨B,_,hd⟩ := discriminant_arithmeticCost
  obtain ⟨L,hL⟩ := absorb_constant B 4
  refine ⟨C^max L N,e*max L N,fun D {x y} hx hy hxD hyD => ?_⟩
  obtain ⟨hp,hc⟩ := h D hx hxD
  rw [pow_mul,← mul_pow]
  exact ⟨fun hi => (hL hp (hd (i:=0) hc (mem_discIndex hi))).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..)),
    (hN hp hx.1 hy.1 hc (h D hy hyD).2).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))⟩

theorem finite_bounded (S : Finset ℂ) (D : ℕ) :
    {x | Eligible A x ∧ (scalarOrbit S x).ncard ≤ D}.Finite := by
  obtain ⟨C,e,h⟩ := costs hA S
  let k := C*D^e
  refine (HeightBox.finite_of_height k (k*k)).subset ?_
  rintro z ⟨hz,hD⟩
  obtain ⟨J,hJ,_,hm,hd,hh⟩ := (h D hz hD).2
  letI := hJ
  let v : J := ⟨z,hm 0⟩
  have ht := Precision.HeightLE.iff_mulHeight.mp (hh J le_rfl (fun _ => v) rfl 0)
  exact ⟨J,inferInstance,hJ,algebraMap J ℂ,v,hd,
    ht.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k hd)),rfl⟩

theorem tail (S : Finset ℂ) {ε : ℝ} (he : 0 < ε) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) {x}, Eligible A x → (scalarOrbit S x).ncard ≤ D →
      (scalarOrbit S x ∩ {z | C*(D:ℝ)^ε < Real.log (max 1 ‖jInvariant z‖)}).ncard*r ≤
        (scalarOrbit S x).ncard := by
  classical
  obtain ⟨M,hM,C,hC,h⟩ := estimates hA S he
  refine ⟨2*M*r*C,by positivity,fun D {x} hx hD => ?_⟩
  obtain ⟨hp,hd,hv⟩ := h D hx hD
  let H := C*(D:ℝ)^ε
  have hH : 0 < H := by unfold H; positivity
  rw [mul_assoc (2*(M:ℝ)*r)]
  let T := scalarOrbit S x ∩ {z | 2*M*r*H < Real.log (max 1 ‖jInvariant z‖)}
  have hT : T.Finite := (finite_orbit hA S hx).subset inter_subset_left
  let E := (hT.image pair).toFinset
  have hE : E.card = T.ncard := by
    rw [← ncard_coe_finset,show (E : Set (Vec 2)) = pair '' T from Set.Finite.coe_toFinset _,
      pair_inj.injOn.ncard_image]
  obtain ⟨F,hF,hf,hs⟩ := tuple_embeddings hv
  have hsub : E ⊆ F := by
    intro u hu
    obtain ⟨_,⟨⟨σ,_,rfl⟩,_⟩,rfl⟩ := (hT.image pair).mem_toFinset.mp hu
    exact (hf _).mpr ⟨σ,pair_map σ x⟩
  have hm : (E.card:ℝ)*(2*M*r*H) ≤ 2*H*(M*(scalarOrbit S x).ncard) := calc
    _ = ∑ _ ∈ E, 2*(M:ℝ)*r*H := by simp
    _ ≤ ∑ u ∈ E, ∑ i, Real.posLog ‖u i‖ := Finset.sum_le_sum fun u hu => by
      obtain ⟨y,⟨_,hy⟩,rfl⟩ := (hT.image pair).mem_toFinset.mp hu
      have hb : Real.log (max 1 ‖jInvariant y‖) ≤ Real.posLog ‖pair y 1‖ := by
        rcases le_total ‖jInvariant y‖ 1 with hh | hh
        · rw [max_eq_left hh,Real.log_one]; exact Real.posLog_nonneg
        rw [max_eq_right hh]
        exact le_max_right _ _
      exact (hy.le.trans hb).trans (Finset.single_le_sum
        (fun i _ => Real.posLog_nonneg (x:=‖pair y i‖)) (Finset.mem_univ 1))
    _ ≤ ∑ u ∈ F, ∑ i, Real.posLog ‖u i‖ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Finset.sum_nonneg fun _ _ => Real.posLog_nonneg)
    _ ≤ 2*H*F.card := by simpa only [Nat.cast_ofNat] using hs
    _ ≤ _ := by rw [hF,← Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)
  change T.ncard*r ≤ _
  rw [← hE]
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_mul]
  refine le_of_mul_le_mul_right ?_ (show 0 < 2*(M:ℝ)*H by positivity)
  convert hm using 1 <;> ring

theorem bounds (S : Finset ℂ) : ScalarBounds S {x | Eligible A x} where
  finite _ hx := finite_orbit hA S hx
  bounded := finite_bounded hA S
  indices := by
    obtain ⟨C,e,h⟩ := indices hA S
    refine ⟨C,e+1,by omega,fun d hd => ?_⟩
    have hh {n : ℕ} (hn : n ≤ C*d^e) : (n:ℝ) ≤ C*(d:ℝ)^(e+1) := by
      rw [← Nat.cast_pow,← Nat.cast_mul,Nat.cast_le]
      exact hn.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hd (by omega)))
    exact ⟨fun _ hx hD hi => hh ((h d hx hx hD hD).1 hi),
      fun _ hx _ hy hxD hyD => hh (h d hx hy hxD hyD).2⟩
  tail ε he r := by
    obtain ⟨C,_,h⟩ := tail hA S he r
    exact ⟨C,fun d _ hx hD => h d hx hD⟩

end
end ZilberPink.Legendre.HeckeExcess.AlgebraicAnchor

/-!
## CM points and finitely many prescribed elliptic isogeny classes

Algebraic and transcendental anchors may occur in the same tuple.
No isogeny relates coordinates from the two collections.
-/

namespace ZilberPink.Legendre.HeckeExcess
open Set Coordinates TriangleCusp ConjugateCount
open IsogenyHeight
noncomputable section

variable {A S : Finset ℂ}

private theorem transcendental_bounds (hA : ∀ a ∈ A, a ∉ twice ∧ ¬ IsAlgebraic ℚ a) (hS : A ⊆ S) :
    ScalarBounds S {x | TranscendentalAnchor.Eligible A x} := by
  refine ⟨fun _ hx => TranscendentalAnchor.finite_orbit hA hS hx,TranscendentalAnchor.finite_bounded hA hS,?_,?_⟩
  · obtain ⟨C,e,h⟩ := TranscendentalAnchor.indices hA hS
    refine ⟨C,e+1,Nat.succ_pos _,fun d hd => ⟨fun x hx _ he => ?_,fun x hx y hy hx' hy' => ?_⟩⟩
    · exact (TranscendentalAnchor.transcendental hA hx (exceptional_algebraic he)).elim
    have hi : matchIndex x y ≤ C*d^(e+1) := (h d hx hy hx' hy').trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hd (Nat.le_add_right ..)))
    exact_mod_cast hi
  intro ε he r
  obtain ⟨C,_,h⟩ := TranscendentalAnchor.tail hA hS he r
  exact ⟨C,fun d _ hx hd => h d hx hd⟩

/-- The anchors are any finite set of complex Legendre parameters.
The input and the optimal points may have transcendental coordinates. -/
theorem finite_complex_orbits {k : ℕ} (Y : Subvariety (power k).X)
    (hA : ∀ a ∈ A, a ∉ twice) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∀ i, parameters x i ∈ exceptional ∨ ∃ c ∈ A, PeriodMatch c (parameters x i)}.Finite := by
  classical
  let P := A.filter (IsAlgebraic ℚ)
  let Q := A.filter fun a => ¬ IsAlgebraic ℚ a
  have hp : ∀ a ∈ P, a ∉ twice ∧ IsAlgebraic ℚ a :=
    fun _ ha => ⟨hA _ (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  have hq : ∀ a ∈ Q, a ∉ twice ∧ ¬ IsAlgebraic ℚ a :=
    fun _ ha => ⟨hA _ (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2⟩
  let X := {x | AlgebraicAnchor.Eligible P x} ∪ {x | TranscendentalAnchor.Eligible Q x}
  have h (T : Finset ℂ) : ∃ S : Finset ℂ, T ⊆ S ∧ ScalarBounds S X := by
    refine ⟨T ∪ Q,Finset.subset_union_left,(AlgebraicAnchor.bounds hp _).union
      (transcendental_bounds hq Finset.subset_union_right) ?_⟩
    intro x hx y hy
    by_contra hn
    have hm := (matchIndex_pos_iff hx.1 hy.1).mp (Nat.pos_of_ne_zero hn)
    exact TranscendentalAnchor.transcendental hq hy ((hm.algebraic_iff hx.1 hy.1).mp (AlgebraicAnchor.algebraic hp hx))
  apply (finite_of_scalar_bounds Y X h).subset
  rintro x ⟨hx,hc⟩
  refine ⟨hx,fun i => ?_⟩
  have hv : parameters x i ∉ twice := AffineLine.coord_notMem _
  rcases hc i with he | ⟨a,ha,he⟩
  · exact Or.inl ⟨hv,Or.inl he⟩
  by_cases ht : IsAlgebraic ℚ a
  · exact Or.inl ⟨hv,Or.inr ⟨a,Finset.mem_filter.mpr ⟨ha,ht⟩,he⟩⟩
  exact Or.inr ⟨hv,a,Finset.mem_filter.mpr ⟨ha,ht⟩,he⟩

end
end ZilberPink.Legendre.HeckeExcess
