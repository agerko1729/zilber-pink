import ZilberPink.FilteredLie.Arithmetic
import ZilberPink.RationalCurves.Line

/-!
# Degrees and counting over fields of complex parameters
-/

/-! Conjugates of a tuple over a possibly transcendental subfield of ℂ. -/

namespace ZilberPink.ConjugateCount
open Set Module IntermediateField
noncomputable section

variable (K : IntermediateField ℚ ℂ) {d : ℕ} (v : Fin d → ℂ)

/-- For a tuple algebraic over K, the degree of the field it generates over K. -/
def relativeDegree := finrank K (adjoin K (range v))

def relativeOrbit : Set (Fin d → ℂ) :=
  {w | ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ K, σ c = c) ∧ σ ∘ v = w}

theorem mem_relativeOrbit_self : v ∈ relativeOrbit K v :=
  ⟨RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩

variable {K v} {w : Fin d → ℂ}

private def overField (σ : ℂ ≃+* ℂ) (h : ∀ c ∈ K, σ c = c) : ℂ →ₐ[K] ℂ :=
  { σ.toRingHom with commutes' := fun c => h c.val c.property }

theorem relativeDegree_eq_of_mem (hw : w ∈ relativeOrbit K v) :
    relativeDegree K w = relativeDegree K v := by
  obtain ⟨σ,h,rfl⟩ := hw
  have he := ((adjoin K (range v)).equivMap (overField σ h)).toLinearEquiv.finrank_eq
  rw [adjoin_map, ← range_comp] at he
  exact he.symm

theorem relativeOrbit_algebraic (hv : ∀ i, IsAlgebraic K (v i)) (hw : w ∈ relativeOrbit K v) :
    ∀ i, IsAlgebraic K (w i) := by
  obtain ⟨σ,h,rfl⟩ := hw
  exact fun i => IsAlgebraic.algHom (overField σ h) (hv i)

private theorem finite_adjoin (hv : ∀ i, IsAlgebraic K (v i)) :
    FiniteDimensional K (adjoin K (range v)) := by
  letI := (finite_range v).to_subtype
  exact finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact (hv i).isIntegral)

theorem relativeDegree_pos (hv : ∀ i, IsAlgebraic K (v i)) : 0 < relativeDegree K v :=
  letI := finite_adjoin hv
  finrank_pos

set_option synthInstance.maxHeartbeats 85000 in
/-- Extend the embedding first to the algebraic closure of K in ℂ, then to ℂ. -/
private theorem extend_embedding {F : IntermediateField K ℂ} [FiniteDimensional K F] (f : F →ₐ[K] ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ t : F, σ t.val = f t := by
  let B := algebraicClosure K ℂ
  haveI : IsAlgClosure K B := algebraicClosure.isAlgClosure K ℂ
  have h (g : F →ₐ[K] ℂ) (t : F) : g t ∈ B := mem_algebraicClosure_iff.mpr
    (IsAlgebraic.algHom g (Algebra.IsAlgebraic.isAlgebraic t))
  have hB : F ≤ B := fun x hx => h F.val ⟨x,hx⟩
  letI := (IntermediateField.inclusion hB).toRingHom.toAlgebra
  letI : IsScalarTower K F B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : F →ₐ[K] B := f.codRestrict B.toSubalgebra (h f)
  let e := AlgEquiv.ofBijective (g.liftNormal B) (AlgHom.normal_bijective K B B _)
  obtain ⟨σ,hσ⟩ := extend_to_complex e.toRingEquiv
  exact ⟨σ,fun t => (hσ (algebraMap F B t)).trans
    (congrArg (algebraMap B ℂ) (g.liftNormal_commutes B t))⟩

/-- All coordinates are conjugated simultaneously. The embeddings over K
are determined by the tuple and all extend to automorphisms of ℂ. -/
theorem ncard_relativeOrbit (hv : ∀ i, IsAlgebraic K (v i)) :
    (relativeOrbit K v).ncard = relativeDegree K v := by
  let F := adjoin K (range v)
  letI : FiniteDimensional K F := finite_adjoin hv
  let z (i : Fin d) : F := ⟨v i, subset_adjoin K _ (mem_range_self i)⟩
  let g := fun f : F →ₐ[K] ℂ => f ∘ z
  have hi : Function.Injective g := by
    intro f f' he
    apply adjoin_algHom_ext K
    rintro _ ⟨i,rfl⟩
    exact congrFun he i
  have he : relativeOrbit K v = range g := by
    ext w
    constructor
    · rintro ⟨σ,h,rfl⟩
      exact ⟨(overField σ h).comp F.val,rfl⟩
    rintro ⟨f,rfl⟩
    obtain ⟨σ,h⟩ := extend_embedding f
    exact ⟨σ,fun c hc => (h (algebraMap K F ⟨c,hc⟩)).trans (f.commutes _), funext fun i => h (z i)⟩
  rw [he,ncard_range_of_injective hi]
  exact AlgHom.natCard_of_splits K F ℂ fun _ => IsAlgClosed.splits _

theorem finite_relativeOrbit (hv : ∀ i, IsAlgebraic K (v i)) : (relativeOrbit K v).Finite :=
  finite_of_ncard_pos ((ncard_relativeOrbit hv).symm ▸ relativeDegree_pos hv)

end
end ZilberPink.ConjugateCount

/-!
## Counting conjugates with small certificates on curves

The tuples may be measured by their absolute degree or by their
degree over the coefficient field. The analytic estimate needs no
arithmetic hypotheses on the variation.
-/

namespace ZilberPink.Coordinates.Variation
open Set ConjugateCount
noncomputable section
variable {C : ModelObj} {r d : ℕ} (V : Variation C.M r) (K : IntermediateField ℚ ℂ) (f : C.X → Vec d)

/-- A tuple counts once if some lift has an orbit loss of at least
two and a certificate with denominator at most `H`. -/
def smallConjugates (H : ℝ) (v : Vec d) : Set (Vec d) :=
  {w ∈ relativeOrbit K v | ∃ y, f y = w ∧ V.highOrbitLoss y ∧ (V.lossCost y : ℝ) ≤ H}

def favorableTuples (A : ℝ) (k : ℕ) (v : Vec d) : Set (Vec d) :=
  V.smallConjugates K f (A * (coordinateDegree v : ℝ)^k) v

private theorem finite_sources (y : Vec d) :
    {v | (relativeOrbit K v).Finite ∧ y ∈ relativeOrbit K v}.Finite := by
  let O := {v | (relativeOrbit K v).Finite ∧ y ∈ relativeOrbit K v}
  rcases O.eq_empty_or_nonempty with he | ⟨v,hv,σ,hs,hσ⟩
  · change O.Finite
    rw [he]
    exact finite_empty
  apply hv.subset
  rintro u ⟨_,τ,ht,hτ⟩
  refine ⟨σ.trans τ.symm,fun c hc => ?_,funext fun i => ?_⟩
  · exact τ.injective ((τ.apply_symm_apply _).trans ((hs c hc).trans (ht c hc).symm))
  exact τ.injective ((τ.apply_symm_apply _).trans (congrFun (hσ.trans hτ.symm) i))

private theorem bounded_cost_finite (hd : sdim (whole C.X) ≤ 1) (H : ℝ) :
    {y | V.highOrbitLoss y ∧ (V.lossCost y : ℝ) ≤ H}.Finite := by
  obtain ⟨_,_,ht⟩ := V.subpower_cost hd 1 zero_lt_one
  exact (ht (max 1 H) (le_max_left ..)).1.subset fun _ hy => ⟨hy.1,hy.2.trans (le_max_right ..)⟩

theorem favorableTuples_finite (hd : sdim (whole C.X) ≤ 1) (A : ℝ) (k : ℕ) (v : Vec d) :
    (V.favorableTuples K f A k v).Finite := by
  apply ((bounded_cost_finite V hd (A * (coordinateDegree v : ℝ)^k)).image f).subset
  rintro _ ⟨_,y,hy,hx⟩
  exact ⟨y,hx,hy⟩

private theorem degree_pos {v : Vec d} (hv : ∀ i, IsAlgebraic ℚ (v i)) : 0 < coordinateDegree v := by
  letI := (finite_range v).to_subtype
  letI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (range v)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i,rfl⟩; exact (hv i).isIntegral)
  exact Module.finrank_pos

variable (hd : sdim (whole C.X) ≤ 1)
include hd

private theorem finite_favorable_power (g : Vec d → ℕ) (A b : ℝ) (k e : ℕ) (he : 0 < e) :
    {v | ((relativeOrbit K v).Finite ∧ 0 < g v) ∧
      (g v : ℝ) ≤ b * ((V.smallConjugates K f (A * (g v : ℝ)^k) v).ncard : ℝ)^e}.Finite := by
  let a := max 1 A * (max 1 b)^k
  let S := fun n : ℕ => {y | V.highOrbitLoss y ∧ (V.lossCost y : ℝ) ≤ a * (n : ℝ)^(e*k)}
  have hs (n) : (S n).Finite := bounded_cost_finite V hd _
  obtain ⟨N,hN⟩ := bound_samples V (V.subpower_cost hd) a 1 (e*k) zero_lt_one
  apply ((hs N).biUnion (fun y _ => finite_sources K (f y))).subset
  rintro v ⟨hv,hx'⟩
  let F := V.smallConjugates K f (A * (g v : ℝ)^k) v
  let n := F.ncard
  change (g v : ℝ) ≤ b * (n : ℝ)^e at hx'
  have hn : n ≠ 0 := by
    intro hz
    rw [hz,Nat.cast_zero,zero_pow he.ne',mul_zero] at hx'
    exact (Nat.cast_pos.mpr (hv.2)).not_ge hx'
  have ht : A * (g v : ℝ)^k ≤ a * (n : ℝ)^(e*k) := by
    have h' : (g v : ℝ) ≤ max 1 b * (n : ℝ)^e :=
      hx'.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
    rw [show a = max 1 A * (max 1 b)^k from rfl,pow_mul,mul_assoc,←mul_pow]
    exact mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (by positivity) h' k) (by positivity) (by positivity)
  have hl : F ⊆ f '' S n := by
    rintro _ ⟨_,y,hy,hv,hb⟩
    exact ⟨y,⟨hv,hb.trans ht⟩,hy⟩
  have hc : n ≤ (S n).ncard :=
    (ncard_le_ncard hl ((hs n).image f)).trans (ncard_image_le (hs n))
  have hb : n ≤ N := by
    apply hN n (hs n).toFinset
    · rw [one_mul,←ncard_eq_toFinset_card _ (hs n)]
      exact Nat.cast_le.mpr hc
    exact fun _ hy => (hs n).mem_toFinset.mp hy
  obtain ⟨w,hw⟩ : F.Nonempty := by
    by_contra he'
    exact hn (by simp [n,not_nonempty_iff_eq_empty.mp he'])
  obtain ⟨y,hy,hy'⟩ := hl hw
  have hyN : y ∈ S N := ⟨hy.1,hy.2.trans (by unfold a; gcongr)⟩
  exact mem_iUnion₂.mpr ⟨y,hyN,hv.1,hy'.symm ▸ hw.1⟩

/-- The tuple itself need not belong to the image of the curve.
The field fixed by the automorphisms is arbitrary. -/
private theorem finite_orbits_with_cost (g : Vec d → ℕ) (A δ ε : ℝ) (k : ℕ) (hδ : 0 < δ) (hε : 0 < ε) :
    {v | ((relativeOrbit K v).Finite ∧ 0 < g v) ∧
      δ * (g v : ℝ)^ε ≤ (V.smallConjugates K f (A * (g v : ℝ)^k) v).ncard}.Finite := by
  obtain ⟨e,he⟩ := exists_nat_gt (1/ε)
  have he' : 0 < e := Nat.cast_pos.mp ((one_div_pos.mpr hε).trans he)
  apply (V.finite_favorable_power K f hd g A (δ⁻¹^e) k e he').subset
  rintro v ⟨hv,hb⟩
  refine ⟨hv,?_⟩
  have h₀ : 1 ≤ (g v : ℝ) := by
    exact_mod_cast (show 1 ≤ g v from hv.2)
  have he₁ : 1 ≤ ε * (e : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hε).mp he.le
  calc
    (g v : ℝ) ≤ (g v : ℝ)^(ε*(e:ℝ)) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h₀ he₁
    _ = ((g v : ℝ)^ε)^e := Real.rpow_mul_natCast (by positivity) _ _
    _ ≤ (δ⁻¹ * ((V.smallConjugates K f (A * (g v : ℝ)^k) v).ncard : ℝ))^e :=
      pow_le_pow_left₀ (by positivity) ((le_inv_mul_iff₀ hδ).mpr hb) _
    _ = _ := mul_pow ..

theorem finite_favorable_orbits (A δ ε : ℝ) (k : ℕ) (hδ : 0 < δ) (hε : 0 < ε) :
    {v | (∀ i, IsAlgebraic ℚ (v i)) ∧
      δ * (coordinateDegree v : ℝ)^ε ≤ (V.favorableTuples K f A k v).ncard}.Finite := by
  apply (V.finite_orbits_with_cost K f hd coordinateDegree A δ ε k hδ hε).subset
  rintro v ⟨hv,h⟩
  have ha : ∀ i, IsAlgebraic K (v i) := fun i => (show IsIntegral K (v i) from (hv i).isIntegral.tower_top).isAlgebraic
  exact ⟨⟨finite_relativeOrbit ha,degree_pos hv⟩,h⟩

theorem finite_relative_orbits (A δ ε : ℝ) (k : ℕ) (hδ : 0 < δ) (hε : 0 < ε) :
    {v | (∀ i, IsAlgebraic K (v i)) ∧
      δ * (relativeDegree K v : ℝ)^ε ≤
        (V.smallConjugates K f (A * (relativeDegree K v : ℝ)^k) v).ncard}.Finite := by
  apply (V.finite_orbits_with_cost K f hd (relativeDegree K) A δ ε k hδ hε).subset
  exact fun _ h => ⟨⟨finite_relativeOrbit h.1,relativeDegree_pos h.1⟩,h.2⟩

end
end ZilberPink.Coordinates.Variation

/-!
## A curve criterion using some of the conjugates

The test counts distinct conjugate parameters, even if there are
several ways to witness an orbit drop. The original point need
not have a small certificate.
-/

namespace ZilberPink.Coordinates.Variation
open Set ConjugateCount
noncomputable section

variable {C : ModelObj} {r d : ℕ} {V : Variation C.M r} {K : IntermediateField ℚ ℂ} {f : C.X → Vec d}

private theorem finiteOptima_iff_many (g : Vec d → ℕ) (hd : sdim (whole C.X) ≤ 1) (hf : Function.Injective f)
    (h : ∀ x, V.highOrbitLoss (B := C) x → (relativeOrbit K (f x)).Finite ∧ 0 < g (f x)) :
    V.FiniteOptima ↔ ∃ (A δ ε : ℝ) (k : ℕ), 0 < δ ∧ 0 < ε ∧ ∀ x, V.highOrbitLoss (B := C) x →
      δ * (g (f x) : ℝ)^ε ≤ (V.smallConjugates (C := C) K f (A * (g (f x) : ℝ)^k) (f x)).ncard := by
  let L := {x | V.highOrbitLoss (B := C) x}
  have he : V.FiniteOptima ↔ L.Finite := by
    simpa only [L,highOrbitLoss,V.domain_point] using V.finiteOptima_iff_loss_two (B := C) hd
  rw [he]
  constructor
  · intro hg
    obtain ⟨A,hA⟩ := (hg.image (V.lossCost (B := C))).bddAbove
    obtain ⟨b,hb⟩ := (hg.image fun x => g (f x)).bddAbove
    have hb' : 0 < (b : ℝ) + 1 := by positivity
    refine ⟨A,((b : ℝ) + 1)⁻¹,1,0,inv_pos.mpr hb',zero_lt_one,fun x hx => ?_⟩
    have hv : f x ∈ V.smallConjugates (C := C) K f (A * (g (f x) : ℝ)^0) (f x) := by
      refine ⟨⟨RingEquiv.refl ℂ,fun _ _ => rfl,rfl⟩,x,rfl,hx,?_⟩
      simp only [pow_zero,mul_one,Nat.cast_le]
      exact hA ⟨x,hx,rfl⟩
    have hh : (V.smallConjugates (C := C) K f (A * (g (f x) : ℝ)^0) (f x)).Finite :=
      (h x hx).1.subset fun _ hy => hy.1
    have hn := (Set.ncard_pos hh).mpr ⟨_,hv⟩
    have hq : (g (f x) : ℝ) ≤ b := Nat.cast_le.mpr (hb ⟨x,hx,rfl⟩)
    rw [Real.rpow_one]
    refine le_trans ((inv_mul_le_iff₀ hb').mpr (show _ ≤ ((b : ℝ) + 1) * 1 by linarith)) ?_
    exact_mod_cast hn
  rintro ⟨A,δ,ε,k,hδ,hε,hk⟩
  have ht := finite_orbits_with_cost V K f hd g A δ ε k hδ hε
  exact (ht.preimage hf.injOn).subset fun x hx => ⟨h x hx,hk x hx⟩

theorem finiteOptima_iff_favorable (hd : sdim (whole C.X) ≤ 1) (hf : Function.Injective f)
    (h : ∀ x, V.highOrbitLoss (B := C) x → ∀ i, IsAlgebraic ℚ (f x i)) :
    V.FiniteOptima ↔ ∃ (A δ ε : ℝ) (k : ℕ), 0 < δ ∧ 0 < ε ∧ ∀ x, V.highOrbitLoss (B := C) x →
      δ * (coordinateDegree (f x) : ℝ)^ε ≤ (V.favorableTuples (C := C) K f A k (f x)).ncard := by
  apply finiteOptima_iff_many coordinateDegree hd hf
  intro x hx
  have hv := h x hx
  have ha : ∀ i, IsAlgebraic K (f x i) := fun i => (show IsIntegral K (f x i) from (hv i).isIntegral.tower_top).isAlgebraic
  exact ⟨finite_relativeOrbit ha,degree_pos hv⟩

/-- An injective tuple map suffices even if the variation itself
does not admit a comparison across conjugates. -/
theorem finiteOptima_iff_many_relative (hd : sdim (whole C.X) ≤ 1) (hf : Function.Injective f)
    (h : ∀ x, V.highOrbitLoss (B := C) x → ∀ i, IsAlgebraic K (f x i)) :
    V.FiniteOptima ↔ ∃ (a δ ε : ℝ) (k : ℕ), 0 < δ ∧ 0 < ε ∧ ∀ x, V.highOrbitLoss (B := C) x →
      let D : ℝ := relativeDegree K (f x)
      δ * D^ε ≤ (V.smallConjugates (C := C) K f (a * D^k) (f x)).ncard := by
  apply finiteOptima_iff_many (relativeDegree K) hd hf
  exact fun x hx => ⟨finite_relativeOrbit (h x hx),relativeDegree_pos (h x hx)⟩

end
end ZilberPink.Coordinates.Variation
