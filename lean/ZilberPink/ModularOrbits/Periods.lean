import ZilberPink.CompactCounts.Dependence
import ZilberPink.ModularOrbits.Classes
import ZilberPink.PeriodBounds.SurfaceArcs

/-!
# Modular periods and auxiliary coordinates

Apply the period-graph inequality with a finite list of auxiliary
coordinates. The algebraic dimension bound concerns the joint list.
A constant base slot contributes no period motion, even at a branch
value of the modular invariant.
-/

namespace ZilberPink.Legendre.HeckeExcess
open Set Filter Coordinates TriangleCusp HorizontalDimension
open scoped Topology MatrixGroups
noncomputable section

variable {k d m q : ℕ} {Y : Subvariety (power k).X} {x : Vec d → (power k).X}
  {z : Vec d → Vec k} {w : Vec d → Vec m} {j : Fin (power k).n}

theorem constant_period {u : Vec d → ℂ} (hu : AnalyticAt ℂ u 0)
    (h : ∀ᶠ t in 𝓝 0, 0 < (u t).im ∧ Delta.J (u t) = Delta.J (u 0)) :
    ∀ᶠ t in 𝓝 0, u t = u 0 := by
  letI : Countable CM.MatZ := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  letI : Countable SL(2,ℤ) := Subtype.val_injective.countable
  let c (A : SL(2,ℤ)) := CM.row A (u 0) 0 / CM.row A (u 0) 1
  let p (A : SL(2,ℤ)) (t : Vec d) := c A - u t
  have ha : ∀ᶠ t in 𝓝 0, ∀ A, AnalyticAt ℂ (p A) t :=
    hu.eventually_analyticAt.mono fun _ ht _ => analyticAt_const.sub ht
  have hb : ∀ᶠ t in 𝓝 0, ∃ A, p A t = 0 := by
    filter_upwards [h] with t ht
    obtain ⟨A,hA⟩ := (Delta.J_eq_iff ht.1 h.self_of_nhds.1).mp ht.2
    exact ⟨A,sub_eq_zero.mpr hA⟩
  obtain ⟨A,hA⟩ := ComplexGerms.exists_eventually_eq_zero_of_countable p ha hb
  exact hA.mono fun _ ht => (sub_eq_zero.mp ht).symm.trans (sub_eq_zero.mp hA.self_of_nhds)

private theorem dim_repeat {v : Vec d → Vec m} (h : DimAtMost (𝓝 0) v q) :
    DimAtMost (𝓝 0) (fun u => Fin.append (v u) (v u)) q := by
  let r := Fin.append (id : Fin m → Fin m) (id : Fin m → Fin m)
  have he : (ArithmeticDerivation.selectCoords r) ∘ v = fun u => Fin.append (v u) (v u) := by
    funext u i
    change v u (r i) = _
    induction i using Fin.addCases <;> simp only [r, Fin.append_left, Fin.append_right, id_eq]
  rw [← he]
  exact h.linearMap _

private theorem append_analytic (hz : AnalyticAt ℂ z 0) (hw : AnalyticAt ℂ w 0) :
    AnalyticAt ℂ (fun u => Fin.append (z u) (w u)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hz l
  simpa only [Fin.append_right] using analyticAt_pi_iff.mp hw l

theorem joint_lower (hx : (power k).M.Plot x) (hz : AnalyticAt ℂ z 0) (hw : AnalyticAt ℂ w 0)
    (hm : ∀ᶠ u in 𝓝 0, ∀ i, 0 < (z u i).im ∧ Delta.J (z u i) + 768 = jInvariant (parameters (x u) i))
    (hj : (power k).M.rep (x 0) j ≠ 0)
    (hi : Function.Injective (fderiv ℂ (fun u => ((power k).M.chart j (x u), z u, w u)) 0))
    (hY : Locus (B := power k) x Y)
    (P : SmoothPiece (power k) Y) (a : P.B.X)
    (hd : DimAtMost (𝓝 0) (fun u => Fin.append (z u) (w u)) q) :
    (d : ℤ) + ((joint k).V.pullback P.regular).monodromyOrbitRank a ≤ sdim Y + q := by
  let B := power k
  let v := fun u => Fin.append (z u) (w u)
  let g := fun u => (B.M.chart j (x u), v u, v u)
  have hv : AnalyticAt ℂ v 0 := append_analytic hz hw
  have hg : AnalyticAt ℂ g 0 := (hx.analytic_chart hj).prod (hv.prod hv)
  let H := fun y : Vec B.n × Vec (k+m) × Vec (k+m) =>
    (y.1, y.2.1 ∘ Fin.castAdd m, y.2.1 ∘ Fin.natAdd k)
  have hH : AnalyticAt ℂ H (g 0) := analyticAt_fst.prod
    (((Segre.analyticAt_restrict (Fin.castAdd m) _).comp (analyticAt_fst.comp analyticAt_snd)).prod
     ((Segre.analyticAt_restrict (Fin.natAdd k) _).comp (analyticAt_fst.comp analyticAt_snd)))
  have he : H ∘ g = fun u => (B.M.chart j (x u), z u, w u) := by
    funext u
    simp [H,g,v,Function.comp_def]
  have hinj : Function.Injective (fderiv ℂ g 0) := by
    rw [←he, fderiv_comp 0 hH.differentiableAt hg.differentiableAt] at hi
    exact fun _ _ hh => hi (congrArg (fderiv ℂ H (g 0)) hh)
  let f := Vieta.regular B (k+m)
  have hG := Vieta.plot hx hv hv
  obtain ⟨Z,hZ⟩ := exists_locus hG
  obtain ⟨S,hS,hs,hf⟩ := modular_flag_lift f (fun i => Vieta.regular_L B (Fin.castAdd m i)) hG (by
    filter_upwards [hm] with u hu i
    rw [Vieta.L_joint,show v u (Fin.castAdd m i) = z u i from Fin.append_left _ _ _]
    exact hu i)
  have hlo := lift_bound (V := (joint k).V) f hS hs hG (Vieta.immersive hx hv hv hj hinj) hf hZ hY P a
  obtain ⟨U,hU,b,hb⟩ := dim_repeat hd
  let K := Vieta.joint (B := B) x v v
  let T := U ∩ K ⁻¹' (Z : Set (Vieta.space B (k+m)).X)
  have hT : T ∈ 𝓝 0 := inter_mem hU hZ.lands
  have hc : closure (K '' T) = (Z : Set (Vieta.space B (k+m)).X) :=
    (closure_minimal (image_subset_iff.mpr inter_subset_right) Z.isClosed).antisymm
      (hZ.minimal _ isClosed_closure (Filter.mem_of_superset hT fun _ hu => subset_closure ⟨_,hu,rfl⟩))
  have hhi : sdim Z ≤ sdim Y + q := by
    rw [← (hZ.image f).unique hY]
    apply sdim_le_add_of_dependent (b := b) f (Vieta.coords_regular B (k+m))
      (fun _ _ _ _ e => ProjectiveModel.Product.ext (congrArg Prod.fst e)
        (AffinePrincipal.vec_injective 1 (congrArg Prod.snd e))) hc
    intro J hJ
    obtain ⟨F,hF,hdf,hvars,hf'⟩ := hb J hJ
    refine ⟨F,hF,hdf,hvars,?_⟩
    rintro ⟨_,u,hu,rfl⟩
    change MvPolynomial.eval (Vieta.coords (Vieta.joint (B := B) x v v u)) F = 0
    rw [Vieta.coords_joint]
    exact hf' ⟨u,hu.1⟩
  omega

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Dimension of periods satisfying fractional linear relations

After the coefficients are fixed, a simple quadratic root adds no
direction. Within a moving class the derivative at one slot determines
that at the representative, in both directions. One constant slot
therefore removes the entire class from the dimension bound.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Filter Module Coordinates HorizontalDimension ArithmeticDerivation
open scoped Topology
noncomputable section

variable {k d q : ℕ}

abbrev entry (w : Vec (k*4)) (i : Fin k) (j : Fin 4) : ℂ := w (Segre.index i j)

private theorem differentiate (δ : ArithmeticDerivation) {a b c e u v : ℂ}
    (ha : δ a = 0) (hb : δ b = 0) (hc : δ c = 0) (he : δ e = 0)
    (h : (a*v+b)*u = c*v+e) :
    (a*v+b)*δ u + (a*u-c)*δ v = 0 := by
  have hg := congrArg δ h
  simp only [map_add, δ.leibniz, smul_eq_mul, ha, hb, hc, he, mul_zero, add_zero] at hg
  linear_combination hg

private theorem zero_iff {a b c e u v x y : ℂ} (h : (a*v+b)*u = c*v+e)
    (hd : a*e ≠ b*c) (he : (a*v+b)*x + (a*u-c)*y = 0) : x = 0 ↔ y = 0 := by
  have hp : (a*v+b)*(a*u-c) = a*e-b*c := by linear_combination a*h
  have hn : (a*v+b)*(a*u-c) ≠ 0 := hp.symm ▸ sub_ne_zero.mpr hd
  constructor
  · intro hx
    rw [hx,mul_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (right_ne_zero_of_mul hn)
  intro hy
  rw [hy,mul_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (left_ne_zero_of_mul hn)

variable {r : Fin k → Fin k} {R F S : Finset (Fin k)}

private theorem rank_bound (A : Set ℂ) {z : Vec k} {w : Vec (k*4)}
    (hr : ∀ i ∉ S, r i ∈ R) (hs : ∀ i ∈ S, r i = i) (hf : ∀ i ∈ F, z i ∈ A)
    (he : ∀ i, (entry w i 0 * z (r i) + entry w i 1) * z i = entry w i 2 * z (r i) + entry w i 3)
    (hn : ∀ i ∉ S, entry w i 0 * entry w i 3 ≠ entry w i 1 * entry w i 2)
    (hc : ∀ i ∈ S, 2 * entry w i 0 * z i + entry w i 1 ≠ entry w i 2) :
    finrank ℂ (directions A (Fin.append z w)) ≤ finrank ℂ (directions A w) + (R \ ((F \ S).image r)).card := by
  let J := R \ ((F \ S).image r)
  let L := directions A (Fin.append z w)
  let P := (selectCoords (Fin.natAdd k : Fin (k*4) → _)).comp L.subtype
  let Q := ((selectCoords (fun i : J => Fin.castAdd (k*4) i.val)).comp L.subtype).comp P.ker.subtype
  have hp : P.range ≤ directions A w := by
    rintro _ ⟨⟨_,δ,hδ,rfl⟩,rfl⟩
    exact ⟨δ,hδ,funext fun i => by simp [P,selectCoords,evaluateAt]⟩
  have hker : ∀ v, Q v = 0 → v = 0 := by
    rintro ⟨⟨_,δ,hδ,rfl⟩,hP⟩ hQ
    have hw (i) : δ (w i) = 0 := by
      have ht : δ (Fin.append z w (Fin.natAdd k i)) = 0 := congrFun hP i
      simpa only [Fin.append_right] using ht
    have hg (i) := differentiate δ (hw _) (hw _) (hw _) (hw _) (he i)
    have hv (i) (hi : i ∉ S) : δ (z i) = 0 ↔ δ (z (r i)) = 0 := zero_iff (he i) (hn i hi) (hg i)
    have hu (j) (hj : j ∈ R) : δ (z j) = 0 := by
      by_cases hd : j ∈ (F \ S).image r
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hf',hs'⟩ := Finset.mem_sdiff.mp hi
        exact (hv i hs').mp (hδ _ (hf i hf'))
      have ht : δ (Fin.append z w (Fin.castAdd (k*4) j)) = 0 := congrFun hQ ⟨j,Finset.mem_sdiff.mpr ⟨hj,hd⟩⟩
      simpa only [Fin.append_left] using ht
    have hz (i) : δ (z i) = 0 := by
      by_cases hs' : i ∈ S
      · have ht := hg i
        rw [hs i hs'] at ht
        have hh : (2*entry w i 0*z i + entry w i 1 - entry w i 2) * δ (z i) = 0 := by
          linear_combination ht
        exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (hc i hs'))
      exact (hv i hs').mpr (hu _ (hr i hs'))
    apply Subtype.ext
    apply Subtype.ext
    change δ ∘ Fin.append z w = 0
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_apply,Fin.append_left,Pi.zero_apply] using hz j
    simpa only [Function.comp_apply,Fin.append_right,Pi.zero_apply] using hw j
  have hi : Function.Injective Q := fun a b h =>
    sub_eq_zero.mp (hker (a - b) (show Q a - Q b = 0 from sub_eq_zero.mpr h))
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi,Fintype.card_coe] at hb
  rw [← P.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (Submodule.finrank_mono hp) hb

theorem hecke_dimension {z : Vec d → Vec k} {w : Vec d → Vec (k*4)}
    (hz : AnalyticAt ℂ z 0) (hw : AnalyticAt ℂ w 0)
    (hr : ∀ i ∉ S, r i ∈ R) (hs : ∀ i ∈ S, r i = i)
    (he : ∀ᶠ u in 𝓝 0, ∀ i, (entry (w u) i 0 * z u (r i) + entry (w u) i 1) * z u i =
      entry (w u) i 2 * z u (r i) + entry (w u) i 3)
    (hn : ∀ i ∉ S, entry (w 0) i 0 * entry (w 0) i 3 ≠ entry (w 0) i 1 * entry (w 0) i 2)
    (hc : ∀ i ∈ S, 2 * entry (w 0) i 0 * z 0 i + entry (w 0) i 1 ≠ entry (w 0) i 2)
    (hf : ∀ i ∈ F, ∀ᶠ u in 𝓝 0, z u i = z 0 i) (hd : DimAtMost (𝓝 0) w q) :
    DimAtMost (𝓝 0) (fun u => Fin.append (z u) (w u)) (q + (R \ ((F \ S).image r)).card) := by
  obtain ⟨A,hA,ha⟩ := hd.exists_constants
  let B := A ∪ range (z 0)
  have h : AnalyticAt ℂ (fun u => Fin.append (z u) (w u)) 0 := by
    refine analyticAt_pi_iff.mpr fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hz j
    simpa only [Fin.append_right] using analyticAt_pi_iff.mp hw j
  have hw' (i j) : ContinuousAt (fun u => entry (w u) i j) 0 := (analyticAt_pi_iff.mp hw _).continuousAt
  have hn' (i) (hi : i ∉ S) :
      ∀ᶠ u in 𝓝 0, entry (w u) i 0 * entry (w u) i 3 ≠ entry (w u) i 1 * entry (w u) i 2 :=
    (((hw' i 0).mul (hw' i 3)).sub ((hw' i 1).mul (hw' i 2)) |>.eventually_ne (sub_ne_zero.mpr (hn i hi))).mono
      fun _ h => sub_ne_zero.mp h
  have hc' (i) (hi : i ∈ S) :
      ∀ᶠ u in 𝓝 0, 2 * entry (w u) i 0 * z u i + entry (w u) i 1 ≠ entry (w u) i 2 := by
    have hd : ContinuousAt (fun u => 2 * entry (w u) i 0 * z u i + entry (w u) i 1 - entry (w u) i 2) 0 :=
      ((((continuousAt_const.mul (hw' i 0)).mul (analyticAt_pi_iff.mp hz i).continuousAt).add (hw' i 1)).sub (hw' i 2))
    exact (hd.eventually_ne (sub_ne_zero.mpr (hc i hi))).mono fun _ h => sub_ne_zero.mp h
  apply DimAtMost.of_directions h (hA.union (finite_range (z 0)))
  filter_upwards [ha,he,(eventually_all_finset F).mpr hf,(eventually_all_finset S).mpr hc',
    (eventually_all_finset Sᶜ).mpr (fun i hi => hn' i (Finset.mem_compl.mp hi))] with u ha he hf hc hn
  have hf' : ∀ i ∈ F, z u i ∈ B := fun i hi => Or.inr ⟨i,(hf i hi).symm⟩
  have hle := rank_bound B hr hs hf' he (fun i hi => hn i (Finset.mem_compl.mpr hi)) hc
  exact hle.trans (Nat.add_le_add_right ((Submodule.finrank_mono (directions_anti subset_union_left _)).trans ha) _)

end
end ZilberPink.Legendre.HeckeExcess

/-!
## Optimality for a plot with fractional linear period relations

Subtract one free period for each non-CM class meeting the constant
coordinates of the algebraic locus. This cancels the possible loss in
passing from the generic orbit to the monodromy orbit.
-/

namespace ZilberPink.Legendre.HeckeExcess
open Set Filter Coordinates TriangleCusp HorizontalDimension
open scoped Topology
noncomputable section
variable {k d q : ℕ} {S R : Finset (Fin k)} {r : Fin k → Fin k}

def HeckeEquation (r : Fin k → Fin k) (z : Vec k) (w : Vec (k*4)) : Prop :=
  ∀ i, (entry w i 0 * z (r i) + entry w i 1) * z i = entry w i 2 * z (r i) + entry w i 3

def HeckeSimple (S : Finset (Fin k)) (z : Vec k) (w : Vec (k*4)) : Prop :=
  (∀ i ∉ S, entry w i 0 * entry w i 3 ≠ entry w i 1 * entry w i 2) ∧
  ∀ i ∈ S, 2 * entry w i 0 * z i + entry w i 1 ≠ entry w i 2

variable {Y : Subvariety (power k).X} {x : Vec d → (power k).X}
  {z : Vec d → Vec k} {w : Vec d → Vec (k*4)} {j : Fin (power k).n}

theorem mixed_germ (hx : (power k).M.Plot x) (hz : AnalyticAt ℂ z 0) (hw : AnalyticAt ℂ w 0)
    (he : ∀ᶠ u in 𝓝 0, HeckeEquation r (z u) (w u)) (hs : HeckeSimple S (z 0) (w 0))
    (hd : DimAtMost (𝓝 0) w q) (hg : GoodClasses (x 0) S R r)
    (ho : point (x 0) ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)))
    (hy : ∀ᶠ u in 𝓝 0, x u ∈ (Y : Set (power k).X))
    (hm : ∀ᶠ u in 𝓝 0, ∀ i, 0 < (z u i).im ∧ Delta.J (z u i) + 768 = jInvariant (parameters (x u) i))
    (hj : (power k).M.rep (x 0) j ≠ 0)
    (hi : Function.Injective (fderiv ℂ (fun u => ((power k).M.chart j (x u), z u, w u)) 0))
    (hq : q ≤ d) :
    ∀ᶠ u in 𝓝 0, x u = x 0 := by
  by_contra hn
  obtain ⟨W,hW⟩ := exists_locus hx
  have hlt : point (x 0) < W := by
    refine lt_of_le_of_ne (singleton_subset_iff.mpr hW.lands.self_of_nhds) ?_
    exact fun h => hn (hW.lands.mono fun _ hu => h.ge hu)
  have hc := ho.2 W (hW.minimal _ Y.isClosed hy) hlt
  rw [Variation.source_defect_point,Variation.source_defect_sdim] at hc
  obtain ⟨P⟩ := (power k).exists_smoothPiece W
  obtain ⟨a,_⟩ := (whole P.B.X).isIrreducible.1
  obtain ⟨hr,hr',hcard,hgap⟩ := hg
  obtain ⟨F,hF,hg⟩ := hgap W hW.lands.self_of_nhds P a
  have hf (i) (hi : i ∈ F) : ∀ᶠ u in 𝓝 0, z u i = z 0 i := by
    apply constant_period (analyticAt_pi_iff.mp hz i)
    filter_upwards [hW.lands,hm] with u hu hm'
    refine ⟨(hm' i).1,add_right_cancel (b := (768 : ℂ)) ?_⟩
    rw [(hm' i).2,(hm.self_of_nhds i).2,hF i hi (x u) hu]
  have hsub : (F \ S).image r ⊆ R := by
    rintro _ hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    exact hr l (Finset.mem_sdiff.mp hl).2
  have hdim := hecke_dimension hz hw hr hr' he hs.1 hs.2 hf hd
  have hlo := joint_lower hx hz hw hm hj hi hW P a hdim
  have hid := Finset.card_sdiff_add_card_eq_card hsub
  omega

end
end ZilberPink.Legendre.HeckeExcess
