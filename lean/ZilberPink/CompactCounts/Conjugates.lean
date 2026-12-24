import ZilberPink.AnalyticZeroSet
import ZilberPink.CompactCounts.OrbitSpan
import ZilberPink.ComplexPoints
import ZilberPink.PGSmooth

/-!
# From joint conjugates of a minor to distinct conjugates of a row

The rows need not be conjugated independently. If each joint
conjugate provides at least one suitable row, a single position
works for a positive fraction of the joint orbit. Equivariance
then preserves that proportion upon projection.
-/

namespace ZilberPink.ConjugateCount.OrbitFrame

open Set Coordinates MvPolynomial
noncomputable section
variable {n m r : ℕ}

def Samples (S : Finset ℂ) (δ : ℝ) (v : Vec n) (A : Set (Vec n)) : Prop :=
  ∃ E : Finset (Vec n), δ * coordinateDegree v ≤ E.card ∧ ∀ u ∈ E, u ∈ A ∧ u ∈ orbit S v

theorem Samples.mono {S : Finset ℂ} {δ : ℝ} {v : Vec n} {A B : Set (Vec n)}
    (h : Samples S δ v A) (hab : A ⊆ B) : Samples S δ v B := by
  obtain ⟨E,hE,he⟩ := h
  exact ⟨E,hE,fun u hu => ⟨hab (he u hu).1,(he u hu).2⟩⟩

private theorem project_row (S : Finset ℂ) {δ H K : ℝ} (hδ : 0 < δ) (hr : r ≤ m)
    (v : Vec n) (w : Vec (r*n+1)) (hv : coordinateHeights v H) (hw : coordinateHeights w K)
    (hrow : ∀ i, row i (Fin.tail w) ∈ orbit S v) (A : Set (Vec n))
    (E : Finset (Vec (r*n+1))) (hE : δ * coordinateDegree w ≤ E.card)
    (he : ∀ u ∈ E, u ∈ orbit S w ∧ ∃ i, row i (Fin.tail u) ∈ A) :
    Samples S (δ / ((m:ℝ)+1)) v A := by
  classical
  have hd : 0 < coordinateDegree w := by
    obtain ⟨F,hF,hf,_⟩ := tuple_embeddings hw
    rw [← hF]
    exact Finset.card_pos.mpr ⟨w,(hf _).mpr ⟨RingEquiv.refl ℂ,rfl⟩⟩
  have hh : 0 < E.card := Nat.cast_pos.mp ((mul_pos hδ (Nat.cast_pos.mpr hd)).trans_le hE)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hh
  obtain ⟨k,_⟩ := (he u hu).2
  letI : Nonempty (Fin r) := ⟨k⟩
  let f := fun (i : Fin r) (z : Vec (r*n+1)) => row i (Fin.tail z)
  let D := fun i => E.filter (fun z => f i z ∈ A)
  obtain ⟨i,hi⟩ := Finite.exists_max (fun j => (D j).card)
  have hc : E ⊆ Finset.univ.biUnion D := by
    intro z hz
    obtain ⟨j,hj⟩ := (he z hz).2
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hz,hj⟩⟩
  have hcard : E.card ≤ (D i).card * (m+1) := calc
    _ ≤ (Finset.univ.biUnion D).card := Finset.card_le_card hc
    _ ≤ ∑ j, (D j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin r, (D i).card := Finset.sum_le_sum (fun j _ => hi j)
    _ = (D i).card * r := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (hr.trans (Nat.le_succ m))
  have hbound : δ / ((m:ℝ)+1) * coordinateDegree w ≤ (D i).card := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact hE.trans (by exact_mod_cast hcard)
  obtain ⟨σ,hs,ht⟩ := hrow i
  have ht' : σ ∘ v = f i w := ht
  have h₁ (z) (hz : z ∈ D i) : z ∈ orbit S w := (he z (Finset.mem_filter.mp hz).1).1
  have h₂ := degree_projection (f i) w (fun _ _ => rfl) hw (ht' ▸ hv.conjugate σ) (D i)
    (fun z hz => let ⟨τ,_,ht⟩ := h₁ z hz; ⟨τ,ht⟩) hbound
  rw [← ht',coordinateDegree_conjugate] at h₂
  refine ⟨(D i).image (f i),h₂,?_⟩
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  refine ⟨(Finset.mem_filter.mp hz).2,?_⟩
  obtain ⟨τ,hτ,rfl⟩ := h₁ z hz
  exact orbit_act (hrow i) hτ

variable (S : Finset ℂ) (h : ℕ) (Q : Fin m → MvPolynomial (Fin n) ℚ)
  (p : MvPolynomial (Fin n) ℂ) (a : Vec m)
  (hp : ∀ v, eval v p = ∑ j, rationalValue v (Q j) * a j)

include hp in
/-- The same proportion works for every minor and every
dependence matrix. The compact region can depend on both. -/
theorem frame_packets :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (r : Fin (m+1)) (c : Fin r.val → Fin m) (b : Fin m → Vec r.val),
      ∃ A : Set (Vec n), IsCompact A ∧ (∀ u ∈ A, eval u p ≠ 0) ∧
        ∀ (v : Vec n) (w : Vec (r.val*n)), coordinateHeights v ((h:ℝ)*Real.log 2) →
          coordinateHeights w ((h:ℝ)*Real.log 2) → eval v p ≠ 0 → (minor Q c w).det ≠ 0 →
          (∀ i, row i w ∈ orbit S v) → (∀ u ∈ orbit S v, Fits Q c b u) → Samples S δ v A := by
  classical
  obtain ⟨δ,hδ,hs⟩ := bounded_tuples S
  refine ⟨δ / ((m:ℝ)+1),by positivity,fun r c b => ?_⟩
  by_cases ex : ∃ v, Fits Q c b v ∧ eval v p ≠ 0
  swap
  · exact ⟨∅,isCompact_empty,fun _ hu => hu.elim,
      fun v _ _ _ hv _ _ hf => (ex ⟨v,hf v (orbit_self _ _),hv⟩).elim⟩
  let q := detForm Q c
  let d := q.map (algebraMap ℚ ℂ)
  have he (w : Vec (r.val*n)) : eval w d = rationalValue w q := eval₂_eq_eval_map .. |>.symm
  obtain ⟨C,hC⟩ := inverse_chart_heights d (rational_coeff q)
  let L := (C*(1+h):ℕ) * Real.log 2
  let R := Real.exp (((r.val*n+1:ℕ) * max L 0 + 1) / δ)
  obtain ⟨A,hA,hn,hgood⟩ := compact_rows Q c b p a hp ex R
  refine ⟨A,hA,hn,fun v w hv hw _ hd hrow hfit => ?_⟩
  have hd' : eval w d ≠ 0 := ((he w).trans (detForm_apply Q c w)).trans_ne hd
  let z : Vec (r.val*n+1) := Fin.cons (eval w d)⁻¹ w
  have hz : coordinateHeights z L := hC w h hw hd'
  obtain ⟨E,hE,hg⟩ := hs hz
  refine project_row S hδ (Nat.lt_succ_iff.mp r.isLt) v z hv hz hrow A E hE ?_
  intro u hu
  obtain ⟨hu,σ,hσ,rfl⟩ := hg _ hu
  refine ⟨⟨σ,hσ,rfl⟩,hgood _ ⟨hu,?_,fun i => hfit _ (orbit_act (hrow i) hσ)⟩⟩
  change σ ((eval w d)⁻¹) * rationalValue (σ ∘ w) q = 1
  rw [rationalValue_conjugate,← he,← map_mul,inv_mul_cancel₀ hd',map_one]

end
end ZilberPink.ConjugateCount.OrbitFrame

/-!
## Charts and compact lifting on arbitrary complex bases
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Filter MvPolynomial
open scoped Topology
noncomputable section
variable (B : ModelObj)

private theorem cone_forms {n : ℕ} {C : Set (Vec n)} (hc : AlgebraicCone C) :
    ∃ F : Finset (MvPolynomial (Fin n) ℂ), ∀ v, v ∈ C ↔ ∀ f ∈ F, eval v f = 0 := by
  classical
  obtain ⟨E,rfl⟩ := hc.1
  obtain ⟨F,hF,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp
    (IsNoetherian.noetherian (Ideal.span E))
  refine ⟨F,fun v => ⟨fun h f hf => h f (hF hf),fun h => ?_⟩⟩
  have hk : Submodule.span (MvPolynomial (Fin n) ℂ) E ≤ RingHom.ker (eval v) := by
    rw [he]
    exact Submodule.span_le.mpr h
  exact fun _ hf => hk (Submodule.subset_span hf)

/-- These lists are uniform over the choice of denominator.
Their coefficients need not be algebraic. -/
theorem complex_chart_forms :
    ∃ F D : Finset (MvPolynomial (Fin B.n) ℂ),
      ∀ j (v : Vec B.n), (∃ x : B.X, B.M.rep x j ≠ 0 ∧ B.M.chart j x = v) ↔
        v j = 1 ∧ (∀ f ∈ F, eval v f = 0) ∧ ∃ f ∈ D, eval v f ≠ 0 := by
  classical
  obtain ⟨C,T,hc,ht,he⟩ := B.M.locallyClosed
  obtain ⟨F,hF⟩ := cone_forms hc
  obtain ⟨D,hD⟩ := cone_forms ht
  refine ⟨F,D,fun j v => ?_⟩
  have h (hv : v j = 1) : v ≠ 0 := fun hh => one_ne_zero (hv.symm.trans (congrFun hh j))
  constructor
  · rintro ⟨x,hx,hv⟩
    have hv' : v j = 1 := (congrFun hv j).symm.trans (div_self hx)
    have hh : v ∈ C \ T := (he v (h hv')).mpr ⟨x,(B.M.rep x j)⁻¹,inv_ne_zero hx,
      hv.symm.trans (funext fun i => div_eq_inv_mul _ _)⟩
    refine ⟨hv',(hF _).mp hh.1,?_⟩
    by_contra! hn
    exact hh.2 ((hD _).mpr hn)
  rintro ⟨hv,hf,p,hp,hn⟩
  obtain ⟨x,a,ha,he⟩ := (he v (h hv)).mp ⟨(hF _).mpr hf,fun hh => hn ((hD _).mp hh _ hp)⟩
  have hd : a * B.M.rep x j = 1 := (congrFun he j).symm.trans hv
  have hx : B.M.rep x j ≠ 0 := right_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  rw [eq_inv_of_mul_eq_one_left hd] at he
  refine ⟨x,hx,?_⟩
  rw [he]
  exact funext fun i => div_eq_inv_mul _ _

theorem lift_compact_chart {j : Fin B.n} {A : Set (Vec B.n)} (hc : IsCompact A)
    (ha : ∀ v ∈ A, ∃ x : B.X, B.M.rep x j ≠ 0 ∧ B.M.chart j x = v) :
    ∃ g : A → B.X, Function.Injective g ∧ IsCompact (range (B.M.point ∘ g)) ∧
      ∀ v, B.M.rep (g v) j ≠ 0 ∧ B.M.chart j (g v) = v.val := by
  choose g hj hg using fun v : A => ha _ v.property
  refine ⟨g,?_,?_,fun v => ⟨hj v,hg v⟩⟩
  · intro u v he
    apply Subtype.ext
    rw [← hg u,he,hg v]
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hc
  apply isCompact_range
  rw [continuous_iff_continuousAt]
  intro u V hV
  obtain ⟨W,hW,h⟩ := ((B.M.eventually_point_iff (g u) (· ∈ V)).mp hV).in_chart (hj u)
  rw [hg u] at hW
  exact ((continuous_subtype_val.tendsto u).eventually hW).mono
    fun w hw => h _ (hj w) ((hg w).symm ▸ hw)

end
end ZilberPink.Coordinates.ModelObj

/-!
## Compact conjugate samples on complex bases

Uniform avoidance of a complex boundary is obtained from
rational monomial evaluation matrices. For bounded coordinate
heights only finitely many column relations can occur. With
each relation fixed, a compact set of nonsingular minors gives
a compact set of rows off the complex boundary. A positive
proportion of the absolute degree is retained.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates MvPolynomial
noncomputable section
variable {n : ℕ}

theorem fixed_forms (F : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ S : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) →
      ∀ f ∈ F, ∀ v : Vec n, eval (σ ∘ v) f = σ (eval v f) := by
  classical
  refine ⟨F.biUnion fun f => f.support.image f.coeff,fun σ hs f hf v => ?_⟩
  simp only [eval_eq',map_sum,map_mul,map_prod,map_pow,Function.comp_apply]
  exact Finset.sum_congr rfl fun i hi => by
    rw [hs _ (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image_of_mem _ hi⟩)]

namespace OrbitFrame

/-- No arithmetic assumption is made on the polynomial.
The compact set itself avoids its full complex zero locus. -/
theorem principal_packet (S : Finset ℂ) (H : ℝ) (p : MvPolynomial (Fin n) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A : Set (Vec n), IsCompact A ∧ (∀ u ∈ A, eval u p ≠ 0) ∧
      ∀ v, coordinateHeights v H → eval v p ≠ 0 → Samples S δ v A := by
  classical
  obtain ⟨h,hh⟩ := exists_nat_gt (H / Real.log 2)
  have hh' : H ≤ (h:ℝ)*Real.log 2 := (div_le_iff₀ (by positivity)).mp hh.le
  obtain ⟨m,Q,a,hp⟩ := exists_rational_columns p
  obtain ⟨δ,hδ,ht⟩ := frame_packets S h Q p a hp
  choose K hK hn hsample using ht
  let T := fun (r : Fin (m+1)) (c : Fin r.val → Fin m) => (finite_coefficients Q c S h).toFinset
  let A := ⋃ r, ⋃ c, ⋃ b : T r c, K r c b.val
  have hA : IsCompact A := isCompact_iUnion fun r => isCompact_iUnion fun c =>
    isCompact_iUnion fun b => hK r c b.val
  refine ⟨δ,hδ,A,hA,?_,fun v hv he => ?_⟩
  · intro u hu
    obtain ⟨r,c,hu⟩ := mem_iUnion₂.mp hu
    obtain ⟨b,hu⟩ := mem_iUnion.mp hu
    exact hn r c b.val u hu
  have hv' : coordinateHeights v ((h:ℝ)*Real.log 2) := fun i => ⟨(hv i).1,(hv i).2.mono hh'⟩
  obtain ⟨r,c,b,w,hb,hw,hd,hs,hf⟩ := select Q S hv'
  have hb' : b ∈ T r c := (finite_coefficients Q c S h).mem_toFinset.mpr
    ⟨hb,w,hw,hd,fun i => hf _ (hs i)⟩
  exact (hsample r c b v w hv' hw he hd hs hf).mono
    (fun u hu => mem_iUnion₂.mpr ⟨r,c,mem_iUnion.mpr ⟨⟨b,hb'⟩,hu⟩⟩)

end OrbitFrame

/-- A bounded-height algebraic point on an arbitrary complex base
has a uniform positive proportion of its conjugates in a compact
part of the base. Any fixed finite set of complex constants may
be preserved, and the bound on coordinate heights is required
only in the chosen chart. -/
theorem compact_packet_complex (B : ModelObj) (S : Finset ℂ) (H : ℝ) :
    ∃ A : Set B.M.Points, IsCompact A ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ (x : B.X) (j : Fin B.n), B.M.rep x j ≠ 0 → coordinateHeights (B.M.chart j x) H →
        ∃ E : Finset B.X, δ * projectiveDegree B x ≤ E.card ∧
          ∀ y ∈ E, B.M.point y ∈ A ∧ B.M.rep y j ≠ 0 ∧
            ∃ σ : ℂ ≃+* ℂ, (∀ c ∈ S, σ c = c) ∧ B.M.chart j y = σ ∘ B.M.chart j x := by
  classical
  obtain ⟨F,D,hchart⟩ := B.complex_chart_forms
  obtain ⟨T,hT⟩ := fixed_forms F
  choose δ hδ K hK hn hs using fun p : D => OrbitFrame.principal_packet (S ∪ T) H p.val
  have hne : Nonempty D := by
    obtain ⟨x⟩ := (inferInstance : Nonempty B.X)
    obtain ⟨j,hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
    obtain ⟨_,_,p,hp,_⟩ := (hchart _ _).mp ⟨x,hj,rfl⟩
    exact ⟨⟨p,hp⟩⟩
  letI := hne
  obtain ⟨q,hq⟩ := Finite.exists_min δ
  let U := fun (j : Fin B.n) (p : D) => K p ∩ {v | v j = 1 ∧ ∀ f ∈ F, eval v f = 0}
  have hU (j : Fin B.n) (p : D) : IsCompact (U j p) := by
    have hf : IsClosed {v : Vec B.n | ∀ f ∈ F, eval v f = 0} := by
      simp_rw [setOf_forall]
      exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (continuous_eval f) continuous_const
    exact (hK p).inter_right ((isClosed_eq (continuous_apply j) continuous_const).inter hf)
  have hl (j : Fin B.n) (p : D) := B.lift_compact_chart (j:=j) (hU j p) (fun v hv =>
    (hchart j v).mpr ⟨hv.2.1,hv.2.2,p.val,p.property,hn p v hv.1⟩)
  choose g hg hc he using hl
  let A := ⋃ j, ⋃ p, range (B.M.point ∘ g j p)
  refine ⟨A,isCompact_iUnion (fun j => isCompact_iUnion (hc j)),δ q,hδ q,fun x j hj hv => ?_⟩
  let v := B.M.chart j x
  obtain ⟨h₁,hf,p,hp,hn⟩ := (hchart j v).mp ⟨x,hj,rfl⟩
  let a : D := ⟨p,hp⟩
  obtain ⟨E,hE,he'⟩ := hs a v hv hn
  have hu (u : E) : u.val ∈ U j a := by
    obtain ⟨hu,σ,hσ,ht⟩ := he' u.val u.property
    refine ⟨hu,?_,?_⟩
    · rw [← ht,Function.comp_apply,h₁,map_one]
    intro f hf'
    rw [← ht,hT σ (fun c hc => hσ c (Finset.mem_union_right S hc)) f hf',hf f hf',map_zero]
  let k : E → U j a := fun u => ⟨u.val,hu u⟩
  have hk : Function.Injective k := by
    intro u t h
    have hw := congrArg Subtype.val h
    exact Subtype.ext hw
  let f := g j a ∘ k
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ ((hg j a).comp hk),Finset.card_univ,Fintype.card_coe,
      projectiveDegree_eq_chart x hj]
    exact (mul_le_mul_of_nonneg_right (hq a) (Nat.cast_nonneg _)).trans hE
  intro y hy
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_,σ,hσ,ht⟩ := he' u.val u.property
  obtain ⟨h₁,h₂⟩ := he j a (k u)
  exact ⟨mem_iUnion₂.mpr ⟨j,a,k u,rfl⟩,h₁,σ,fun c hc => hσ c (Finset.mem_union_left T hc),
    h₂.trans ht.symm⟩

end
end ZilberPink.ConjugateCount
