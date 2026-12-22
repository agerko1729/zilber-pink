import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import ZilberPink.CommonPole.Congruences
import ZilberPink.TubeModelPair
import ZilberPink.YPLine

/-! Curves whose values agree at an arbitrarily large set of parameters. -/

namespace ZilberPink.Legendre.ModularValuation.CuspFamily

open Set Factors Coordinates TriangleCusp ModelObj
noncomputable section

variable {k : ℕ} (F : CuspFamily k)

theorem exists_degree (k d : ℕ) (hd : 0 < d) : ∃ F : CuspFamily k, F.d = d := by
  refine ⟨⟨fun i => Nat.nth Nat.Prime i.val, fun _ => Nat.prime_nth_prime _,
    (Nat.nth_strictMono Nat.infinite_setOf_prime).injective.comp Fin.val_injective,
    d,hd,fun _ => 0,by simp⟩,rfl⟩

theorem product_ne : (F.product:ℂ) ≠ 0 := by
  exact_mod_cast (show F.product ≠ 0 from Finset.prod_ne_zero_iff.mpr (fun j _ => (F.prime j).ne_zero))

theorem offset_inj : Function.Injective F.offset := by
  intro i j he
  by_contra hn
  obtain ⟨V,hV⟩ := exists_over_prime (F.prime j)
  have hp : (F.p j:ℂ) ≠ 0 := by exact_mod_cast (F.prime j).ne_zero
  have hh := V.toSubring.mul_mem (F.offset_div_mem j V hV hn) (natCast_mem V.toSubring (F.p j))
  rw [div_mul_cancel₀ _ hp,he] at hh
  exact F.offset_out j V hV hh

theorem free_int (r : ℤ) {u : Fin k → ℂ}
    (h : ∀ i, u i ∉ twice ∧ jInvariant (u i) = (F.poly i).eval (r:ℂ)) : DisjointCusp.Free u := by
  refine free_of_places (fun i => (h i).1) fun i => ?_
  obtain ⟨V,hV⟩ := exists_over_prime (F.prime i)
  refine ⟨V,fun j => ?_⟩
  rw [(h j).2,F.integral_iff i V hV (intCast_mem V.toSubring r),not_not]

def concurrent : CuspFamily k where
  p := F.p
  prime := F.prime
  inj := F.inj
  d := F.d
  pos := F.pos
  b := fun i => Polynomial.X - Polynomial.C ((F.omitted i:ℤ)^2) * Polynomial.X^F.d
  degree := fun _ => (Polynomial.natDegree_sub_le _ _).trans (max_le
    (by rw [Polynomial.natDegree_X];exact F.pos)
    (Polynomial.natDegree_mul_le.trans (by simp)))

theorem concurrent_eval (i : Fin k) (t : ℂ) :
    (F.concurrent.poly i).eval t = t^F.d+(F.product:ℂ)^2*t+
      (1-(F.product:ℂ)^3*t^F.d)*F.offset i := by
  rw [eval_poly]
  change t^F.d + F.offset i + (F.product:ℂ)^2 *
    Polynomial.aeval t (Polynomial.X-Polynomial.C ((F.omitted i:ℤ)^2)*Polynomial.X^F.d) = _
  simp only [map_sub,map_mul,map_pow,Polynomial.aeval_X,map_natCast]
  have h₀ : (F.p i:ℂ) ≠ 0 := by exact_mod_cast (F.prime i).ne_zero
  rw [F.product_eq i,Nat.cast_mul,offset]
  field_simp
  ring

theorem recover (hk : 2 ≤ k) :
    ∃ P : MvPolynomial (Fin k) ℂ, ∀ t, MvPolynomial.eval (fun i => (F.concurrent.poly i).eval t) P = t := by
  let i : Fin k := ⟨0,by omega⟩
  let j : Fin k := ⟨1,by omega⟩
  have hi : i ≠ j := by simp [i,j]
  have h₀ := sub_ne_zero.mpr (F.offset_inj.ne hi)
  have h₁ := F.product_ne
  let D := (MvPolynomial.X i - MvPolynomial.X j)*MvPolynomial.C (F.offset i-F.offset j)⁻¹
  let Q := (1-D)*MvPolynomial.C ((F.product:ℂ)^3)⁻¹
  refine ⟨(MvPolynomial.X i-D*MvPolynomial.C (F.offset i)-Q)*MvPolynomial.C ((F.product:ℂ)^2)⁻¹,fun t => ?_⟩
  let a := fun i => (F.concurrent.poly i).eval t
  have hh : MvPolynomial.eval a D = 1-(F.product:ℂ)^3*t^F.d := by
    simp only [D,map_mul,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,a,F.concurrent_eval]
    field_simp
    ring
  change MvPolynomial.eval a _ = t
  simp only [Q,map_mul,map_sub,map_one,hh,MvPolynomial.eval_X,MvPolynomial.eval_C]
  rw [show a i = _ from F.concurrent_eval i t]
  field_simp
  ring

def parameters : Finset ℂ := Polynomial.nthRootsFinset F.d ((F.product:ℂ)^3)⁻¹

theorem parameters_card : F.parameters.card = F.d := by
  classical
  have hr := Complex.isPrimitiveRoot_exp F.d F.pos.ne'
  have hp := inv_ne_zero (pow_ne_zero 3 F.product_ne)
  rw [parameters,Polynomial.nthRootsFinset,Multiset.toFinset_card_of_nodup (hr.nthRoots_nodup hp),
    hr.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq _ F.pos)]

theorem mem_parameters (t : ℂ) : t ∈ F.parameters ↔ 1-(F.product:ℂ)^3*t^F.d = 0 := by
  have h := F.product_ne
  rw [parameters,Polynomial.mem_nthRootsFinset F.pos]
  field_simp
  rw [sub_eq_zero,eq_comm]

theorem concurrent_equal {t : ℂ} (ht : t ∈ F.parameters) (i j : Fin k) :
    (F.concurrent.poly i).eval t = (F.concurrent.poly j).eval t := by
  rw [F.concurrent_eval,F.concurrent_eval,(F.mem_parameters t).mp ht,zero_mul,zero_mul]

theorem concurrent_distinct {t : ℂ} (ht : t ∉ F.parameters) :
    Function.Injective (fun i => (F.concurrent.poly i).eval t) := by
  intro i j he
  simp only [F.concurrent_eval] at he
  exact F.offset_inj (mul_left_cancel₀ (mt (F.mem_parameters t).mpr ht) (add_left_cancel he))

end
end ZilberPink.Legendre.ModularValuation.CuspFamily

/-!
# Lifting every parameter to a single component

The classical Legendre invariant is proper on the punctured line.
Its joint map is therefore closed in the complex topology. A
cofinite set of parameters admitting lifts on a fixed component
must then be the whole line.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors TriangleCusp ModelObj AffineLine PathCover
noncomputable section

/-- Clearing denominators introduces no points above either puncture. -/
private theorem jgraph (z t : ℂ) :
    256*(1-z+z^2)^3 = t*(z^2*(1-z)^2) ↔ z ∉ twice ∧ jInvariant z = t := by
  by_cases hz : z = 0
  · simp [hz,twice]
  by_cases he : z = 1
  · simp [he,twice]
  have hn : z^2*(1-z)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hz) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm he)))
  simp [twice,hz,he,jInvariant,div_eq_iff hn]

/-- Inversion preserves the invariant and reduces to the closed unit disk. -/
theorem proper_jInvariant : IsProperMap (fun z : punctured twice => jInvariant z.val) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  constructor
  · unfold jInvariant
    refine Continuous.div (by fun_prop) (by fun_prop) (fun z => ?_)
    have h : z.val ≠ 0 ∧ z.val ≠ 1 := by simpa [twice] using (show z.val ∉ twice from z.property)
    exact mul_ne_zero (pow_ne_zero _ h.1) (pow_ne_zero _ (sub_ne_zero.mpr h.2.symm))
  intro K hK
  let E := {w : ℂ × ℂ | 256*(1-w.1+w.1^2)^3 = w.2*(w.1^2*(1-w.1)^2)}
  have hE : IsClosed E := isClosed_eq (by fun_prop) (by fun_prop)
  let S := Prod.fst '' ((Metric.closedBall (0:ℂ) 1 ×ˢ K) ∩ E)
  have hs : IsCompact S := (((isCompact_closedBall _ _).prod hK).inter_right hE).image continuous_fst
  have hm (z : ℂ) : z ∈ S ↔ ‖z‖ ≤ 1 ∧ z ∉ twice ∧ jInvariant z ∈ K := by
    constructor
    · rintro ⟨⟨v,t⟩,⟨⟨hv,ht⟩,he⟩,rfl⟩
      obtain ⟨h,h'⟩ := (jgraph v t).mp he
      exact ⟨mem_closedBall_zero_iff.mp hv,h,h'.symm ▸ ht⟩
    rintro ⟨h,hz,ht⟩
    exact ⟨(z,jInvariant z),⟨⟨mem_closedBall_zero_iff.mpr h,ht⟩,(jgraph ..).mpr ⟨hz,rfl⟩⟩,rfl⟩
  have hi {z : ℂ} (hz : z ∉ twice) : z⁻¹ ∉ twice ∧ jInvariant z⁻¹ = jInvariant z := by
    have h : z ≠ 0 ∧ z ≠ 1 := by simpa [twice] using hz
    exact ⟨by simp [twice,h.1,h.2],jInvariant_inv h.1 h.2⟩
  rw [Subtype.isCompact_iff]
  have he : Subtype.val '' ((fun z : punctured twice => jInvariant z.val) ⁻¹' K) =
      S ∪ (fun z : ℂ => z⁻¹) '' S := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      rcases le_total ‖u.val‖ 1 with h|h
      · exact Or.inl ((hm _).mpr ⟨h,u.property,hu⟩)
      obtain ⟨hv,hv'⟩ := hi u.property
      exact Or.inr ⟨u.val⁻¹,(hm _).mpr ⟨by rw [norm_inv];exact inv_le_one_of_one_le₀ h,hv,hv'.symm ▸ hu⟩,inv_inv _⟩
    rintro (h|⟨v,hv,rfl⟩)
    · exact ⟨⟨z,((hm _).mp h).2.1⟩,((hm _).mp h).2.2,rfl⟩
    obtain ⟨_,hn,ht⟩ := (hm _).mp hv
    exact ⟨⟨v⁻¹,(hi hn).1⟩,show jInvariant v⁻¹ ∈ K from (hi hn).2.symm ▸ ht,rfl⟩
  rw [he]
  refine hs.union (hs.image_of_continuousOn (continuousOn_id.inv₀ fun z hz => ?_))
  exact fun he => ((hm _).mp hz).2.1 (by simp [twice,show z = 0 from he])

private def toJ (k : ℕ) (x : (power k).M.Points) := js (origin.slot line k) ((power k).M.value x)

private theorem proper_toJ (k : ℕ) : IsProperMap (toJ k) := by
  have hu : IsProperMap (fun x : line.M.Points => jInvariant (coord (line.M.value x))) :=
    proper_jInvariant.comp (classicalLine twice).symm.isProperMap
  have hc (n : ℕ) : Continuous (toJ n) :=
    continuous_pi fun i => hu.continuous.comp (origin.slot_regular line n i).onPoints.continuous
  induction k with
  | zero =>
    letI : Subsingleton (power 0).M.Points := ⟨fun u v =>
      congrArg origin.M.point (Subsingleton.elim (origin.M.value u) (origin.M.value v))⟩
    exact (hc 0).isProperMap
  | succ k ih =>
    let e := (power k).M.classicalPair line.M
    let g : Vec (k+1) → Vec k × ℂ := fun v => (Fin.tail v,v 0)
    have hg : Continuous g := (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0)
    have hh := (ih.prodMap hu).comp e.isProperMap
    have he : g ∘ toJ (k+1) =
        Prod.map (toJ k) (fun x : line.M.Points => jInvariant (coord (line.M.value x))) ∘ e := by
      funext x
      apply Prod.ext
      · funext i
        simp only [Function.comp_apply,g,Fin.tail,toJ,js,ModelObj.slot,Fin.cases_succ]
        rfl
      rfl
    exact isProperMap_of_comp_of_t2 (hc (k+1)) hg (he.symm ▸ hh)

variable {k : ℕ} {f : Fin k → Polynomial ℂ} {Y : Subvariety (power k).X}

/-- Lifts on an irreducible curve exist even at parameters where
the invariant map is ramified. -/
theorem polynomialCurve_lift (hY : (Y : Set (power k).X) ⊆ polynomialCurve f)
    (hp : 0 < sdim Y) (t : ℂ) :
    ∃ x ∈ (Y : Set (power k).X), ∀ i, js (origin.slot line k) x i = (f i).eval t := by
  let g : ℂ → Vec k := fun z i => (f i).eval z
  let T := g ⁻¹' (toJ k '' ((power k).M.value ⁻¹' (Y : Set (power k).X)))
  have hg : Continuous g := continuous_pi fun i => (f i).continuous
  have ht : IsClosed T := ((proper_toJ k).isClosedMap _ (Y.isClosed.preimage (power k).M.continuous_value)).preimage hg
  have he (z : ℂ) : z ∈ T ↔ ∃ x ∈ (Y : Set (power k).X), ∀ i, js (origin.slot line k) x i = (f i).eval z := by
    constructor
    · rintro ⟨x,hx,hh⟩
      exact ⟨_,hx,congrFun hh⟩
    rintro ⟨x,hx,hh⟩
    exact ⟨(power k).M.point x,hx,funext hh⟩
  have hf : Tᶜ.Finite := (polynomialCurve_cofinite hY hp).2.subset fun z hz h => hz ((he z).mpr h)
  have ho : IsOpen T := isClosed_compl_iff.mp hf.isClosed
  obtain ⟨x,hx⟩ := Y.isIrreducible.nonempty
  obtain ⟨z,hz⟩ := hY hx
  have hu := IsClopen.eq_univ ⟨ht,ho⟩ ⟨z,(he z).mpr ⟨x,hx,hz⟩⟩
  exact (he t).mp (hu.ge (mem_univ t))

/-- Each prescribed collision gives a different optimal singleton
on every positive-dimensional component of the concurrent family. -/
theorem CuspFamily.concurrent_optima (F : CuspFamily k) (hk : 3 ≤ k)
    (hY : (Y : Set (power k).X) ⊆ polynomialCurve F.concurrent.poly) (hp : 0 < sdim Y) :
    F.d ≤ (optima (joint k).V.data.e (inside (Y : Set (power k).X))).ncard := by
  letI := (power k).M.t1
  choose x hx h using polynomialCurve_lift hY hp
  obtain ⟨P,hP⟩ := F.recover (by omega)
  have he (t : ℂ) : MvPolynomial.eval (js (origin.slot line k) (x t)) P = t := by
    rw [funext (h t),hP]
  let a := fun t => point (x t)
  have hi : Function.Injective a := by
    intro s t ht
    have hu : x s = x t := singleton_injective (congrArg (fun Z : Subvariety (power k).X => (Z : Set (power k).X)) ht)
    exact (he s).symm.trans (by rw [hu,he])
  have hfree (n : ℕ) (u : Fin k → ℂ)
      (hu : ∀ i, u i ∉ twice ∧ jInvariant (u i) = (F.concurrent.poly i).eval (n:ℂ)) : DisjointCusp.Free u :=
    F.concurrent.free_int n (by simpa using hu)
  have hs : a '' (F.parameters : Set ℂ) ⊆ optima (joint k).V.data.e (inside (Y : Set (power k).X)) := by
    rintro _ ⟨t,ht,rfl⟩
    have hu := polynomialCurve_optimal hk hfree (hY (hx t)) (fun i j => by rw [h t i,h t j,F.concurrent_equal ht i j])
    exact ⟨singleton_subset_iff.mpr (hx t),fun Z hZ hlt => hu.2 Z (Subset.trans hZ hY) hlt⟩
  have hn := ncard_le_ncard hs (F.concurrent.finite_optima Y.isClosed hY)
  rwa [ncard_image_of_injective _ hi,ncard_coe_finset,F.parameters_card] at hn

end
end ZilberPink.Legendre.ModularValuation
