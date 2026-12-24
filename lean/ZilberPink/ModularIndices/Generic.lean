import ZilberPink.AALDescent
import ZilberPink.ModularIndices.Criterion
import ZilberPink.ModularOrbits.ConstantFactors
import ZilberPink.ABZDefined
import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.ModularIndices.Bounds
import ZilberPink.HeckeSurfaceArithmetic
import ZilberPink.ModularIndices.Relations
import ZilberPink.ArithmeticGainFinite
import ZilberPink.AndreOort.Hecke
import ZilberPink.AffinePowerProduct
import ZilberPink.GenericSliceWitnesses

/-!
# Geometric genericity in powers of the modular curve

Compare Aslanyan, Eterović and Fowler, Theorem 1.1
(https://arxiv.org/abs/2509.03160). The proof first treats
relative source-defect drops in Legendre coordinates, then the
unlikely locus expressed through non-CM classes of j-invariants.
The last section reduces general modular optimal finiteness to
finding one polynomial with algebraic coefficients per arithmetic
input. It does not construct such a polynomial in general.
-/

/-!
## Arithmetic coordinate projections of a prescribed size

While the dimension of a projected image is smaller than that of
the input, one new slot projects onto the whole cylinder. Indeed,
otherwise the generic fiber would have only finitely many values
in each of the remaining slots.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Function Coordinates DisjointCusp TriangleCusp Factors AffineLine ProjectiveModel
open ModelObj (origin origin_stable)
noncomputable section

variable {k m : ℕ} (Y : Subvariety (power k).X) (e : Fin m → Fin k)

private theorem projection_cons (i : Fin k) (x : (power k).X) :
    projection (Fin.cons i e) x = Product.mk (projection e x) (origin.slot line k i x) := by
  apply parameters_injective
  funext j
  have h := congrFun (projection_values (Fin.cons i e) x) j
  refine h.trans ?_
  induction j using Fin.cases with
  | zero => rfl
  | succ j => exact (congrFun (projection_values e x) j).symm

private def cylinder : Subvariety (power (m+1)).X :=
  (power m).M.productVariety line.M (project e Y) (whole line.X)

private theorem project_le_cylinder (i : Fin k) : project (Fin.cons i e) Y ≤ cylinder Y e := by
  apply closure_minimal _ (cylinder Y e).isClosed
  rintro _ ⟨x,hx,rfl⟩
  rw [projection_cons]
  exact ⟨subset_closure ⟨x,hx,rfl⟩,mem_univ _⟩

private theorem exists_cylinder (hd : sdim (project e Y) < sdim Y) :
    ∃ i ∉ range e, project (Fin.cons i e) Y = cylinder Y e := by
  classical
  by_contra! hn
  let I := ↥(range e)ᶜ
  let Z (i : I) := project (Fin.cons i.val e) Y
  have ht (i : I) : ∃ b : line.X, ¬ (project e Y : Set (power m).X) ⊆
      {z | Product.mk z b ∈ (Z i : Set (power (m+1)).X)} := by
    have hlt := lt_of_le_of_ne (project_le_cylinder Y e i.val) (hn _ i.property)
    obtain ⟨⟨z,b⟩,hz,hz'⟩ := not_subset.mp hlt.not_ge
    exact ⟨b,fun h => hz' (h hz.1)⟩
  choose b hb using ht
  let E (i : I) := {z | Product.mk z (b i) ∈ (Z i : Set (power (m+1)).X)}
  have hc (i : I) : IsClosed (E i) :=
    (Z i).isClosed.preimage ((power m).M.regular_mk_right line.M (b i)).continuous
  obtain ⟨x,hx,hE⟩ := not_subset.mp
    (bounds_union (Y := Y) (fun i : I => pull_proper e (hc i) (hb i))).2
  let F := fiberIn (projection e) Y (projection e x)
  have hv (i : Fin k) : ((fun z => parameters z i) '' F).Finite := by
    by_cases hi : i ∈ range e
    · obtain ⟨j,rfl⟩ := hi
      refine (finite_singleton (parameters (projection e x) j)).subset ?_
      rintro _ ⟨z,hz,rfl⟩
      exact (congrFun (projection_values e z) j).symm.trans (congrArg (fun v => parameters v j) hz.2)
    let a : I := ⟨i,hi⟩
    let D := {v : line.X | Product.mk (projection e x) v ∈ (Z a : Set (power (m+1)).X)}
    have hD : IsClosed D := (Z a).isClosed.preimage ((power m).M.regular_mk_left line.M (projection e x)).continuous
    have hnD : D ≠ univ := fun h => hE (mem_iUnion_of_mem a (show b a ∈ D from h.ge (mem_univ _)))
    have hf : D.Finite := (CofiniteTopology.isClosed_iff.mp hD).resolve_left hnD
    refine (hf.image coord).subset ?_
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨origin.slot line k i z,?_,rfl⟩
    change Product.mk (projection e x) _ ∈ (project (Fin.cons i e) Y : Set (power (m+1)).X)
    rw [←show projection e z = projection e x from hz.2,← projection_cons]
    exact subset_closure ⟨z,hz.1,rfl⟩
  have hf : F.Finite := ((Set.Finite.pi' hv).preimage parameters_injective.injOn).subset
    (fun y hy i => ⟨y,hy,rfl⟩)
  exact hd.ne ((power k).image_dimension_of_finite_fiber (power m) (projection_regular e) hx hf)

private theorem cylinder_dim : sdim (cylinder Y e) = sdim (project e Y) + 1 :=
  ((power m).M.sdim_productVariety line.M (project e Y) (whole line.X)).trans
    (congrArg (sdim (project e Y) + ·) (sdim_whole twice))

private theorem cylinder_arithmetic
    (ha : Chow.DefinedOverAlgebraics (power m).M.chow (project e Y : Set _)) :
    Chow.DefinedOverAlgebraics (power (m+1)).M.chow (cylinder Y e : Set _) := by
  apply (DisjointCusp.stable (m+1)).defined_of_mapsTo (cylinder Y e).isClosed
  intro σ x hx
  rw [origin.power_act_succ line origin_stable stable_line]
  exact ⟨((DisjointCusp.stable m).image_eq_of_definedOverAlgebraics ha σ).le ⟨x.fst,hx.1,rfl⟩,mem_univ _⟩

private theorem enlarge_arithmetic (he : Injective e)
    (ha : Chow.DefinedOverAlgebraics (power m).M.chow (project e Y : Set _))
    (n : ℕ) (hd : sdim (project e Y) + n ≤ sdim Y) :
    ∃ g : Fin (m+n) → Fin k, Injective g ∧
      Chow.DefinedOverAlgebraics (power (m+n)).M.chow (project g Y : Set _) := by
  induction n generalizing m with
  | zero => exact ⟨e,he,ha⟩
  | succ n ih =>
    obtain ⟨i,hi,hh⟩ := exists_cylinder Y e (by omega)
    rw [show m + (n+1) = (m+1) + n by omega]
    refine ih (Fin.cons i e) (Fin.cons_injective_iff.mpr ⟨hi,he⟩) ?_ ?_
    · rw [hh]
      exact cylinder_arithmetic Y e ha
    rw [hh,cylinder_dim]
    omega

/-- An arithmetic projection of codimension at least c yields an
arithmetic projection in dimension of the input plus c slots. -/
theorem arithmetic_projection_of_codimension (he : Injective e)
    (ha : Chow.DefinedOverAlgebraics (power m).M.chow (project e Y : Set _))
    {d : ℕ} (hd : (d : ℤ) + sdim (project e Y) ≤ sdim Y + m) :
    ∃ g : Fin d → Fin k, Injective g ∧
      Chow.DefinedOverAlgebraics (power d).M.chow (project g Y : Set _) := by
  rcases le_total d m with h|h
  · let u : Fin d → Fin m := Fin.castLE h
    have hr : project u (project e Y) = project (e ∘ u) Y :=
      image_projection (origin.slot_regular line k) Y e u
    refine ⟨e ∘ u,he.comp (Fin.castLE_injective h),?_⟩
    rw [←hr]
    exact (projection_regular u).imageClosure_defined (DisjointCusp.stable m)
      (DisjointCusp.stable d) (projection_act u) ha
  have h' := enlarge_arithmetic Y e he ha (d - m) (by omega)
  rwa [Nat.add_sub_of_le h] at h'

theorem arithmetic_projection_size (S : Set (Fin k))
    (ha : Chow.DefinedOverAlgebraics (power (Nat.card S)).M.chow (project (places S) Y : Set _))
    (c : ℕ) (hd : sdim (project (places S) Y) + c ≤ S.ncard) :
    ∃ T : Set (Fin k), (T.ncard : ℤ) = sdim Y + c ∧
      Chow.DefinedOverAlgebraics (power (Nat.card T)).M.chow (project (places T) Y : Set _) := by
  let d := (sdim Y).toNat + c
  have hdim : (d : ℤ) = sdim Y + c := by
    have : 0 ≤ sdim Y := Int.natCast_nonneg _
    dsimp only [d]
    omega
  obtain ⟨g,hg,h⟩ := arithmetic_projection_of_codimension Y (places S) (places_injective S) ha
    (d := d) (by have hc : Nat.card S = S.ncard := Nat.card_coe_set_eq S; omega)
  let T := range g
  have ht : T.ncard = d := by
    rw [show T = g '' univ from image_univ.symm,ncard_image_of_injective _ hg]
    simp
  refine ⟨T,by rw [ht,hdim],?_⟩
  choose r hr using fun i => show ∃ j, g j = places T i from places_mem T i
  have he : project r (project g Y) = project (places T) Y :=
    (image_projection (origin.slot_regular line k) Y g r).trans
      (congrArg (fun t => project t Y) (funext hr))
  rw [←he]
  exact (projection_regular r).imageClosure_defined (DisjointCusp.stable _) (DisjointCusp.stable _)
    (projection_act r) h

end
end ZilberPink.Legendre.HeckeExcess

/-! ## Projection of a dense union with algebraic constant coordinates -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
open private project_constant from ZilberPink.ModularIndices.Bounds
noncomputable section

/-- The projected closure is arithmetic. Some member has dimension
at most the generic fiber dimension of the projection. -/
theorem dense_projection {k : ℕ} (S : Set (Fin k))
    {Y : Subvariety (power k).X} {A : Set (Subvariety (power k).X)}
    (hA : ∀ W ∈ A, W ≤ Y) (hd : (Y : Set (power k).X) ⊆ closure (locus A))
    (hf : ∀ W ∈ A, S ⊆ frozen W)
    (ha : ∀ W ∈ A, ∀ x ∈ (W : Set (power k).X), ∀ i ∈ S, IsAlgebraic ℚ (parameters x i)) :
    Chow.DefinedOverAlgebraics (power (Nat.card ↥S)).M.chow (project (places S) Y : Set _) ∧
      ∃ W ∈ A, sdim W ≤ sdim Y - sdim (project (places S) Y) := by
  let m := Nat.card ↥S
  let e := places S
  let f := projection_regular e
  constructor
  · let T := projection e '' locus A
    have he : (project e Y : Set (power m).X) = closure T := by
      refine le_antisymm (closure_minimal (image_subset_iff.mpr (hd.trans ?_)) isClosed_closure)
        (closure_mono (image_mono (iUnion₂_subset hA)))
      exact closure_minimal (fun _ hx => subset_closure (mem_image_of_mem _ hx))
        (isClosed_closure.preimage f.continuous)
    rw [he]
    apply ((DisjointCusp.stable m).definedOverAlgebraics_iff_invariant isClosed_closure).mpr
    intro σ
    have hfix : EqOn ((DisjointCusp.stable m).act σ) id T := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨W, hw, hx⟩ := mem_iUnion₂.mp hx
      refine parameters_injective (funext fun i => ((ordinary_parameters m).equivariant i σ _).trans ?_)
      apply σ.fix
      change IsAlgebraic ℚ (parameters (projection e x) i)
      rw [show parameters (projection e x) i = parameters x (e i) from congrFun (projection_values e x) i]
      exact ha W hw x hx _ (places_mem S i)
    rw [((DisjointCusp.stable m).act σ).image_closure, image_congr hfix, image_id]
  obtain ⟨D, hD, hn, hb⟩ := f.generic_relative_dim Y
  obtain ⟨x, hx, hout⟩ := not_subset.mp (show ¬ locus A ⊆ D from fun h => hn (hd.trans (closure_minimal h hD)))
  obtain ⟨W, hw, hx⟩ := mem_iUnion₂.mp hx
  have he := project_constant S hx (fun i hi y hy => by
    obtain ⟨c, hc⟩ := hf W hw hi
    exact (hc hy).trans (hc hx).symm)
  have h := hb W (hA W hw) (fun h => hout (h hx))
  change sdim W - sdim (project (places S) W) ≤ sdim Y - sdim (project (places S) Y) at h
  rw [he, (power m).point_dim, sub_zero] at h
  exact ⟨W, hw, h⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-! ## On a relative open set all orbit loss is visible on algebraic constants -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates TriangleCusp DisjointCusp AffineLine IsogenyHeight
open private level level_closed separated project_constant rank_bound from ZilberPink.ModularIndices.Bounds
open private generic_arithmetic from ZilberPink.ModularIndices.Envelopes
noncomputable section

variable {k : ℕ}
local notation "a₀" => Classical.arbitrary (ModelObj.X (power 0))

private theorem ordinary_rank (Y : Subvariety (power k).X) :
    (system a₀ k).data.a Y = (joint k).V.data.a Y := by
  have h := defect_on_slice a₀ Y (fun _ _ _ ⟨i,_⟩ => Fin.elim0 i)
  simp only [Variation.source_defect_sdim] at h
  omega

/-- Exclude the proper level tests up to the input's transcendental
index cutoff. A match at general points of a retained member involving
a transcendental coordinate must then persist on the whole input. -/
theorem arithmetic_rank_stratum (Y : Subvariety (power k).X) :
    ∃ O, IsOpen O ∧ ((Y : Set (power k).X) ∩ O).Nonempty ∧
      ∀ W ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)),
        ((W : Set (power k).X) ∩ O).Nonempty → ∃ S : Set (Fin k), S ⊆ frozen W ∧
          (∀ i ∈ S, ∀ x ∈ (W : Set (power k).X), IsAlgebraic ℚ (parameters x i)) ∧
          (joint k).V.data.a Y - (joint k).V.data.a W ≤
            (joint (Nat.card ↥S)).V.data.a (project (places S) Y) -
              (joint (Nat.card ↥S)).V.data.a (project (places S) W) ∧
          (1 ≤ (joint (Nat.card ↥S)).V.data.a (project (places S) W) ∨
            (repeatedAlgebraic a₀ W).ncard ≤ 2) := by
  obtain ⟨N,hN⟩ := transcendental_index_bound Y.isClosed
  let A := fun p : Fin k × Fin k × Fin N => level p.1 p.2.1 (p.2.2.val+1)
  let I := {p // ¬ (Y : Set (power k).X) ⊆ A p}
  let O := ⋂ t : I, (A t.val)ᶜ
  have ho : IsOpen O := isOpen_iInter_of_finite fun t => (level_closed _ _ (Nat.succ_pos _)).isOpen_compl
  obtain ⟨y,hy,_,hg⟩ := generic_arithmetic Y
  have hO : y ∈ O := mem_iInter.mpr fun t h => t.property
    (Subset.trans ((DisjointCusp.stable k).le_envelope Y) (hg _ _ _ (Nat.succ_pos _) h))
  refine ⟨O,ho,⟨y,hy,hO⟩,?_⟩
  rintro W hw ⟨z,hz,hz'⟩
  obtain ⟨x,hx,hf,hg⟩ := generic_arithmetic W
  let S := {i | IsAlgebraic ℚ (parameters x i)}
  have he {i} (hi : i ∈ frozen W) {u} (hu : u ∈ (W : Set (power k).X)) : parameters u i = parameters x i := by
    obtain ⟨c,hc⟩ := hi
    exact (hc hu).trans (hc hx).symm
  have hp := project_constant S hx (fun i hi _ hu => he (hf i hi) hu)
  have hs : separated a₀ S x := by
    refine fun i hi => ⟨?_,fun j hj hm => hi ((hm.algebraic_iff (coord_notMem _) (coord_notMem _)).mp hj)⟩
    rintro (hc|⟨j,_⟩)
    · exact hi (exceptional_algebraic hc)
    exact Fin.elim0 j
  have hr := rank_bound (Y:=Y) a₀ hx hs (by
    intro i hi j _ hm
    let n := matchIndex (parameters x i) (parameters x j)
    obtain ⟨hn,hc⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) hm
    have ht := Subset.trans ((DisjointCusp.stable k).le_envelope W) (hg i j n hn hc)
    have hb := hN W hw i j (fun u hu =>
      (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n,hn,ht hu⟩)
      ⟨x,hx,.inl hi⟩ x hx
    let t : Fin k × Fin k × Fin N := (i,j,⟨n-1,lt_of_lt_of_le (Nat.sub_lt hn Nat.zero_lt_one) hb⟩)
    have heq : A t = level i j n := congrArg (level i j) (Nat.sub_add_cancel hn)
    have hul : (Y : Set (power k).X) ⊆ A t := by
      by_contra h
      exact mem_iInter.mp hz' ⟨t,h⟩ (heq.symm ▸ ht hz)
    rw [heq] at hul
    exact fun u hu => (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n,hn,hul hu⟩)
  rw [←Variation.domain_point,←hp] at hr
  simp only [ordinary_rank] at hr
  refine ⟨S,fun i hi => hf i hi,fun i hi u hu => (he (hf i hi) hu).symm ▸ hi,by omega,?_⟩
  rw [hp,Variation.domain_point]
  let v := projection (places S) x
  have hr' : 0 ≤ (joint _).V.pointOrbitRank v := Filtered.rank_nonneg _ _
  rcases hr'.eq_or_lt with hzv|hpos
  · right
    have hc := ((ordinary_decomposition _).point_zero_iff v).mp hzv.symm
    have hu : repeatedAlgebraic a₀ W = ∅ := by
      refine eq_empty_of_forall_notMem fun i ⟨hi,_,_,_,u,hu,ha,hn,_⟩ => ?_
      rw [he hi hu] at ha hn
      obtain ⟨j,rfl⟩ := exists_place (show i ∈ S from ha)
      have ht : parameters v j = parameters x (places S j) := congrFun (projection_values _ x) j
      exact hn (.inl (ht ▸ hc j))
    rw [hu,ncard_empty]
    exact Nat.zero_le _
  left
  change 1 ≤ (joint _).V.pointOrbitRank v
  omega

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj
noncomputable section
variable {k : ℕ} (Y : Subvariety (power k).X)

/-- If a coordinate projection is defined over the algebraic numbers,
its dimension is at most one below its generic period orbit dimension. -/
def SmallArithmeticProjections : Prop :=
  ∀ S : Set (Fin k), Chow.DefinedOverAlgebraics (power (Nat.card ↥S)).M.chow
    (project (places S) Y : Set _) → (joint (Nat.card ↥S)).V.data.e (project (places S) Y) ≤ 1

private def projectedDrops (S : Set (Fin k)) : Set (Subvariety (power k).X) :=
  {W | W ≤ Y ∧ S ⊆ frozen W ∧ (∀ i ∈ S, ∀ x ∈ (W : Set (power k).X), IsAlgebraic ℚ (parameters x i)) ∧
    sdim Y - sdim W + 2 ≤ (joint (Nat.card ↥S)).V.data.a (project (places S) Y)}

/-- The open stratum reduces all but finitely many optima to fibers
over algebraic points in a projection of large orbit codimension. -/
private theorem bound_drops (O : Set (power k).X) (ho : IsOpen O) (hne : ((Y : Set (power k).X) ∩ O).Nonempty)
    (hs : ∀ W ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)), W < Y →
      ((W : Set (power k).X) ∩ O).Nonempty → (repeatedAlgebraic (Classical.arbitrary (power 0).X) W).ncard ≤ 2 ∨
        ∃ S, W ∈ projectedDrops Y S)
    (hp : ∀ S, ¬ (Y : Set (power k).X) ⊆ closure (ZilberPink.locus (projectedDrops Y S))) :
    (joint k).V.BoundsDrops (B:=power k) Y := by
  let a := Classical.arbitrary (power 0).X
  let V := (joint k).V
  let P := {W ∈ optima V.data.e (inside (Y : Set (power k).X)) | (repeatedAlgebraic a W).ncard ≤ 2 ∧ W < Y}
  let F := fun S => closure (ZilberPink.locus (projectedDrops Y S))
  let C : Set (Set (power k).X) := insert Oᶜ (range F ∪ (fun W : Subvariety (power k).X => (W : Set _)) '' P)
  have hP : P.Finite := (finite_optima_one_algebraic_relation a Y.isClosed).subset fun _ h => ⟨h.1,h.2.1⟩
  have hC : C.Finite := ((finite_range F).union (hP.image _)).insert _
  have hc (D) (hd : D ∈ C) : IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D := by
    rcases hd with rfl|⟨S,rfl⟩|⟨W,hw,rfl⟩
    · obtain ⟨y,hy,hyo⟩ := hne
      exact ⟨ho.isClosed_compl,fun h => h hy hyo⟩
    · exact ⟨isClosed_closure,hp S⟩
    exact ⟨W.isClosed,hw.2.2.not_ge⟩
  have hclosed : IsClosed (⋃₀ C) := by rw [sUnion_eq_biUnion]; exact hC.isClosed_biUnion fun D hd => (hc D hd).1
  letI := (power k).M.locallyCompactSpace_points
  obtain ⟨x,hx,hn⟩ := (power k).M.exists_avoiding_countable Y hC.countable hc
  refine ⟨(Y : Set _) ∩ ⋃₀ C,Y.isClosed.inter hclosed,lt_of_le_of_ne inter_subset_left (fun e => hn (e.ge hx).2),?_⟩
  intro Z hz hlt
  have hi := sdim_strictMono (power k).smooth.1
  obtain ⟨W,hw,hzw,he⟩ := exists_optimal_above sdim V.data.e (inside (Y : Set (power k).X)) (sdim Y)
    (fun _ h => hi.monotone h) (fun _ _ _ _ h => hi h) hz
  have hl : W < Y := lt_of_le_of_ne hw.1 fun e => (he.trans_lt hlt).ne (congrArg V.data.e e)
  intro y hy
  refine ⟨hz hy,?_⟩
  by_cases h : y ∈ O
  · rcases hs W hw hl ⟨y,hzw hy,h⟩ with hh|⟨S,hS⟩
    · exact ⟨_,.inr (.inr ⟨W,⟨hw,hh,hl⟩,rfl⟩),hzw hy⟩
    exact ⟨F S,.inr (.inl (mem_range_self S)),subset_closure (mem_iUnion₂.mpr ⟨W,hS,hzw hy⟩)⟩
  exact ⟨_,.inl rfl,h⟩

/-- Rank loss on a dense family would force an arithmetic projection
of defect at least two. No assumption of full rank on Y is needed. -/
theorem bounds_of_arithmetic_projections (h : SmallArithmeticProjections Y) :
    (joint k).V.BoundsDrops (B:=power k) Y := by
  obtain ⟨O,ho,hne,ht⟩ := arithmetic_rank_stratum Y
  refine bound_drops Y O ho hne ?_ ?_
  · intro W hW hlt hw
    obtain ⟨S,hs,ha,hr,hp|hp⟩ := ht W hW hw
    · have hh := hW.2 Y Subset.rfl hlt
      rw [Variation.source_defect_sdim,Variation.source_defect_sdim] at hh
      exact .inr ⟨S,hlt.le,hs,ha,by omega⟩
    exact .inl hp
  intro S hd
  obtain ⟨ha,W,hW,hc⟩ := dense_projection S (fun _ hw => hw.1) hd (fun _ hw => hw.2.1)
    (fun _ hw x hx i hi => hw.2.2.1 i hi x hx)
  have hb := h S ha
  rw [Variation.source_defect_sdim] at hb
  have hr := hW.2.2.2
  omega

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors
noncomputable section
variable {k : ℕ} (Y : Subvariety (power k).X)

/-- It suffices to exclude arithmetic projections of this one size.
This condition is empty in codimension at most one. -/
theorem geometrically_generic {d : ℕ} (hd : sdim Y + 2 = d)
    (h : ∀ g : Fin d → Fin k, Function.Injective g →
      ¬ Chow.DefinedOverAlgebraics (power d).M.chow (project g Y : Set _)) :
    (joint k).V.BoundsDrops (B:=power k) Y := by
  refine bounds_of_arithmetic_projections Y (fun S ha => ?_)
  let m := Nat.card ↥S
  let T := project (places S) Y
  have hu : (joint m).V.data.a T ≤ (m:ℤ) :=
    ((joint m).V.domain_mono (le_whole T)).trans_eq (standard_power_domain origin m)
  change (joint m).V.data.e T ≤ 1
  rw [Variation.source_defect_sdim]
  by_contra! hr
  have hdim : (d:ℤ) + sdim T ≤ sdim Y + m := by omega
  obtain ⟨g,hg,hdef⟩ := arithmetic_projection_of_codimension Y (places S) (places_injective S) ha hdim
  exact h g hg hdef

/-- On a curve, the non-density estimate gives finiteness of all optima. -/
theorem finite_generic_curve (hd : sdim Y = 1)
    (h : ∀ g : Fin 3 → Fin k, Function.Injective g →
      ¬ Chow.DefinedOverAlgebraics (power 3).M.chow (project g Y : Set _)) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite :=
  (geometrically_generic Y (by omega) h).finite_curve hd.le

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-! ## Geometric genericity in affine modular invariant coordinates -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp AffineLine Factors IsogenyHeight
open ModularValuation (tupleJ tupleJ_into closed_constant closed_correspondence)
open private generic_arithmetic from ZilberPink.ModularIndices.Envelopes
noncomputable section
variable {k d : ℕ}

/-- Distinct isogeny classes among the non-CM entries of an affine j-tuple. -/
def jClasses (y : (target k).X) : Set (Set (Fin k)) :=
  (fun i => {j | ∃ n, 0 < n ∧ CM.Correspondence n (tupleJ y i) (tupleJ y j)}) ''
    {i | ¬ ∃ z : ℂ, 0 < z.im ∧ UpperCharts.QuadraticSlope z ∧ tupleJ y i = Delta.J z + 768}

private theorem slot (x : (power k).X) (i : Fin k) :
    tupleJ (invariants k x) i = jInvariant (parameters x i) := congrFun (tupleJ_into _) i

private theorem cm_slot (x : (power k).X) (i : Fin k) :
    parameters x i ∈ exceptional ↔
      ∃ z : ℂ, 0 < z.im ∧ UpperCharts.QuadraticSlope z ∧ jInvariant (parameters x i) = Delta.J z + 768 := by
  have hp : parameters x i ≠ 0 ∧ parameters x i ≠ 1 := by
    simpa [twice] using coord_notMem (ModelObj.origin.slot line k i x)
  exact exceptional_iff_singular_modulus hp.1 hp.2

theorem jClasses_invariants (x : (power k).X) :
    jClasses (invariants k x) = parameterClasses (parameters x) := by
  have hm (i j) := periodMatch_iff_correspondence (x := parameters x i) (y := parameters x j)
    (coord_notMem _) (coord_notMem _)
  simp only [jClasses, parameterClasses, slot, cm_slot, hm]

def projectionJ (g : Fin d → Fin k) (y : (target k).X) := into (tupleJ y ∘ g)

theorem projectionJ_regular (g : Fin d → Fin k) :
    (target k).M.RegularInCharts (target d).M (projectionJ g) := by
  apply AffinePrincipal.regular_of_vec _ (AffinePrincipal.nonzero _)
  exact fun i => ⟨(g i).succ, fun y => congrFun (tupleJ_into (tupleJ y ∘ g)) i⟩

/-- Zariski closure of the coordinate projection. -/
abbrev projectJ (g : Fin d → Fin k) (C : Subvariety (target k).X) :=
  (projectionJ_regular g).imageClosure C

private theorem projectJ_invariants (g : Fin d → Fin k) (Y : Subvariety (power k).X) :
    projectJ g ((regular_invariants k).imageClosure Y) = (regular_invariants d).imageClosure (project g Y) := by
  have he : projectionJ g ∘ invariants k = invariants d ∘ projection g := by
    funext x
    apply congrArg into
    exact funext fun i => (slot x (g i)).trans (congrArg jInvariant (congrFun (projection_values g x) i)).symm
  have hc {A B : ModelObj} {f : A.X → B.X} (hf : Continuous f) (S : Set A.X) :
      closure (f '' closure S) = closure (f '' S) :=
    (closure_minimal (image_closure_subset_closure_image hf) isClosed_closure).antisymm
      (closure_mono (image_mono subset_closure))
  apply SetLike.coe_injective
  change closure (projectionJ g '' closure (invariants k '' (Y : Set _))) =
    closure (invariants d '' closure (projection g '' (Y : Set _)))
  rw [hc (A := target k) (B := target d) (projectionJ_regular g).continuous,
    hc (A := power d) (B := target d) (regular_invariants d).continuous, ← image_comp, ← image_comp, he]

/-- A full tuple anywhere on the image closure rules out a persistent
CM constant or a fixed Hecke correspondence upstairs. -/
private theorem full_above {Y : Subvariety (power k).X}
    (hg : ∃ y ∈ ((regular_invariants k).imageClosure Y : Set (target k).X), (jClasses y).ncard = k) :
    (k : ℤ) ≤ (joint k).V.data.a Y := by
  obtain ⟨y, hy, h⟩ := hg
  obtain ⟨b, rfl⟩ := invariants_surjective k y
  rw [jClasses_invariants] at h
  have hb := HeckeSurface.free_of_rank (h.trans (Nat.card_fin k).symm)
  obtain ⟨x, hx, hf, hl⟩ := generic_arithmetic Y
  have ht {T : Set (target k).X} (hc : IsClosed T) (hs : (Y : Set (power k).X) ⊆ invariants k ⁻¹' T) :
      invariants k b ∈ T := closure_minimal (image_subset_iff.mpr hs) hc hy
  have hr : Free (parameters x) := by
    constructor
    · intro i hi
      obtain ⟨c,hc⟩ := hf i (exceptional_algebraic hi)
      have hv := ht (closed_constant i (jInvariant (parameters x i))) (fun u hu =>
        (slot u i).trans (congrArg jInvariant ((hc hu).trans (hc hx).symm)))
      have he := (slot b i).symm.trans hv
      apply hb.1 i
      rwa [cm_slot, he, ← cm_slot]
    intro i j hij hm
    obtain ⟨n,hn,he⟩ := (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp hm
    have hu := ht (closed_correspondence i j n hn) (fun u hu => by
      simp only [mem_preimage, mem_setOf_eq, slot]
      exact hl i j n hn he ((DisjointCusp.stable k).le_envelope Y hu))
    simp only [mem_setOf_eq, slot] at hu
    exact hb.2 i j hij ((periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨n,hn,hu⟩)
  have hs : (joint k).V.pointOrbitRank x = k :=
    (rank_ordinary k x).trans (congrArg Int.ofNat (hr.rank.trans (Nat.card_fin k)))
  exact hs.symm.trans_le (((joint k).V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩)

private theorem nondense_classes (C : Subvariety (target k).X)
    (hg : ∃ y ∈ (C : Set (target k).X), (jClasses y).ncard = k)
    (h : ∀ Y, (regular_invariants k).imageClosure Y = C → (joint k).V.BoundsDrops Y) :
    closure {y ∈ (C : Set (target k).X) | ((jClasses y).ncard : ℤ) < k - sdim C} ⊂ (C : Set (target k).X) := by
  letI := (power k).M.noetherian
  let f := regular_invariants k
  let T := {y ∈ (C : Set (target k).X) | ((jClasses y).ncard : ℤ) < k - sdim C}
  let S := invariants k ⁻¹' T
  refine lt_iff_le_not_ge.mpr ⟨closure_minimal (fun _ hy => hy.1) C.isClosed, fun hdense => ?_⟩
  let F := maximalMembers (inside (closure S))
  have hF : F.Finite := finite_maximalMembers_inside isClosed_closure
  have hc : (C : Set (target k).X) ⊆ locus (f.imageClosure '' F) := by
    refine hdense.trans (closure_minimal ?_ ((hF.image f.imageClosure).isClosed_biUnion fun Z _ => Z.isClosed))
    intro y hy
    obtain ⟨x, rfl⟩ := invariants_surjective k y
    obtain ⟨Y, hY, hx⟩ := exists_maximal_inside isClosed_closure
      (show point x ∈ inside (closure S) from singleton_subset_iff.mpr (subset_closure hy))
    exact mem_iUnion₂.mpr ⟨_, ⟨Y, hY, rfl⟩, subset_closure ⟨x, hx rfl, rfl⟩⟩
  obtain ⟨_, ⟨Y, hY, rfl⟩, hle⟩ := covered_by_one (target k) (hF.image _).countable hc
  have he : f.imageClosure Y = C := le_antisymm (closure_minimal (image_subset_iff.mpr (hY.1.trans
    (closure_minimal (fun _ hx => hx.1) (C.isClosed.preimage f.continuous)))) C.isClosed) hle
  have hdim := f.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)
  rw [he] at hdim
  have hr := full_above (Y := Y) (he.symm ▸ hg)
  obtain ⟨D, hD, ht, hW⟩ := h Y he
  refine ht.not_ge ((GenericSlice.dense_in_component (A := power k) hY).trans (closure_minimal ?_ hD))
  rintro x ⟨hx, hy⟩
  have hl := hx.2
  rw [jClasses_invariants] at hl
  apply hW (point x) (singleton_subset_iff.mpr hy) _ rfl
  rw [Variation.source_defect_point, rank_ordinary, Variation.source_defect_sdim]
  change ((parameterClasses (parameters x)).ncard : ℤ) < _ - _
  omega
/-- Non-density of modular points whose number of non-CM classes is
strictly below the codimension, assuming a full tuple and arithmetic
non-descent for all coordinate projections of the indicated size. -/
theorem geometrically_generic_invariants (C : Subvariety (target k).X)
    (hg : ∃ y ∈ (C : Set (target k).X), (jClasses y).ncard = k) (hd : sdim C + 2 = d)
    (h : ∀ g : Fin d → Fin k, Function.Injective g →
      ¬ Chow.DefinedOverAlgebraics (target d).M.chow (projectJ g C : Set _)) :
    closure {y ∈ (C : Set (target k).X) | ((jClasses y).ncard : ℤ) < k - sdim C} ⊂ (C : Set (target k).X) := by
  refine nondense_classes C hg (fun Y he => ?_)
  have hdim := (regular_invariants k).dimension_of_finite_fiberIn Y
    (fun x => (finite_invariants k x).subset inter_subset_right)
  rw [he] at hdim
  apply geometrically_generic Y (hdim ▸ hd)
  intro g hi ha
  apply h g hi
  rw [←he, projectJ_invariants]
  exact (regular_invariants d).imageClosure_defined (DisjointCusp.stable d) (stable_target d)
    (invariants_equivariant d) ha

/-! ## From affine arithmetic points to all complex inputs -/

/-- A condition in affine modular coordinates. The input is defined
over the algebraic numbers and has a tuple of full rank. Only
algebraic tuples below the strict codimension threshold are tested. -/
def ArithmeticJNonDensity (k : ℕ) : Prop :=
  ∀ C : Subvariety (target k).X, Chow.DefinedOverAlgebraics (target k).M.chow (C : Set (target k).X) →
    (∃ y ∈ (C : Set (target k).X), (jClasses y).ncard = k) →
    closure {y ∈ (C : Set (target k).X) | (∀ i, IsAlgebraic ℚ (tupleJ y i)) ∧
      ((jClasses y).ncard : ℤ) < k - sdim C} ⊂ (C : Set (target k).X)

private theorem arithmetic_j_bound (h : ∀ m ≤ k, ArithmeticJNonDensity m)
    (Y : Subvariety (power k).X) (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set _)) :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ x ∈ (Y : Set (power k).X), (∀ i, IsAlgebraic ℚ (parameters x i)) →
        (joint k).V.data.e (point x) < (joint k).V.data.e Y → x ∈ D := by
  obtain ⟨m, hm, e, ha, hr, hp⟩ := HeckeDivisor.independent_projection Y
  let f := projection_regular e
  let g := regular_invariants m
  let Z := f.imageClosure Y
  let C := g.imageClosure Z
  have hz := f.imageClosure_defined (DisjointCusp.stable _) (DisjointCusp.stable _) (projection_act e) hY
  have hc := g.imageClosure_defined (DisjointCusp.stable _) (stable_target m) (invariants_equivariant m) hz
  have hd : sdim C = sdim Y := by
    have hdim := g.dimension_of_finite_fiberIn Z (fun x => (finite_invariants m x).subset inter_subset_right)
    exact hdim.trans (hp Y le_rfl).1
  have hg : ∃ y ∈ (C : Set (target m).X), (jClasses y).ncard = m := by
    obtain ⟨x, hx, he⟩ := ((joint m).V.domain_isGreatest Z).1
    refine ⟨invariants m x, subset_closure (mem_image_of_mem _ hx), ?_⟩
    rw [jClasses_invariants]
    rw [rank_ordinary] at he
    exact Int.ofNat_inj.mp (he.trans hr)
  let S := {y ∈ (C : Set (target m).X) | (∀ i, IsAlgebraic ℚ (tupleJ y i)) ∧
      ((jClasses y).ncard : ℤ) < m - sdim C}
  have hs : closure S ⊂ (C : Set (target m).X) := h m hm C hc hg
  let T := invariants m ⁻¹' closure S
  have hc' : IsClosed T := isClosed_closure.preimage g.continuous
  refine ⟨projection e ⁻¹' T, hc'.preimage f.continuous, ?_, ?_⟩
  · intro hh
    have hi : (Z : Set (power m).X) ⊆ T := closure_minimal (image_subset_iff.mpr hh) hc'
    exact hs.not_ge (closure_minimal (image_subset_iff.mpr hi) isClosed_closure)
  intro x hx hA he
  apply subset_closure
  refine ⟨subset_closure ⟨_, subset_closure (mem_image_of_mem _ hx), rfl⟩, ?_, ?_⟩
  · intro i
    have he' : parameters (projection e x) i = parameters x (e i) := congrFun (projection_values e x) i
    rw [slot, he']
    exact invariant_algebraic (hA _)
  have pt : f.imageClosure (point x) = point (projection e x) := by
    apply SetLike.coe_injective
    change closure (projection e '' {x}) = {projection e x}
    rw [image_singleton, isClosed_singleton.closure_eq]
  have hl := (hp (point x) (singleton_subset_iff.mpr hx)).2.trans_lt he
  rw [pt, Variation.source_defect_point, rank_ordinary, Variation.source_defect_sdim, ha] at hl
  rw [jClasses_invariants, hd]
  exact hl

private theorem finite_residual_of_j (h : ∀ m ≤ k, ArithmeticJNonDensity m)
    (Y : Subvariety (power k).X) (hY : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set _)) :
    {x | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ ResidualTuple x}.Finite := by
  letI := (power k).M.noetherian
  letI : WellFoundedLT (Subvariety (power k).X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety (power k).X =>
      (⟨Y, Y.isClosed⟩ : TopologicalSpace.Closeds (power k).X)) (fun _ _ h => h)
  induction Y using (wellFounded_lt (α := Subvariety (power k).X)).induction with
  | h Y ih =>
    by_cases hy : ∃ x, point x = Y
    · obtain ⟨x, rfl⟩ := hy
      exact (finite_singleton x).subset (fun _ ht => ht.1.1 rfl)
    let T := {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set _)) ∧ ResidualTuple x}
    obtain ⟨D, hD, hd, hx⟩ := arithmetic_j_bound h Y hY
    have hs : closure T ⊂ (Y : Set (power k).X) := by
      refine lt_iff_le_not_ge.mpr ⟨closure_minimal (fun _ ht => ht.1.1 rfl) Y.isClosed, fun ht => ?_⟩
      apply hd
      refine ht.trans (closure_minimal ?_ hD)
      intro t ht'
      have hu : point t < Y := lt_of_le_of_ne ht'.1.1 (fun e => hy ⟨t, e⟩)
      exact hx t (ht'.1.1 rfl) ht'.2.1 (ht'.1.2 Y Subset.rfl hu)
    have hc := closure_algebraic_parameters (T := T) (fun _ hx => hx.2.1)
    refine ((finite_maximalMembers_inside isClosed_closure).biUnion fun Z hz =>
      ih Z ((show (Z : Set (power k).X) ⊆ closure T from hz.1).trans_lt hs)
        ((DisjointCusp.stable k).component_defined isClosed_closure hc hz)).subset ?_
    intro x hx'
    obtain ⟨Z, hz, he⟩ := exists_maximal_inside isClosed_closure
      (show point x ∈ inside (closure T) from singleton_subset_iff.mpr (subset_closure hx'))
    exact mem_iUnion₂.mpr ⟨Z, hz, optimal_restrict hx'.1 he (hz.1.trans hs.le), hx'.2⟩

/-- An affine arithmetic point condition suffices for finiteness in
all complex Legendre inputs, without any genericity requirement
on those inputs. The arithmetic condition itself remains open. -/
theorem finite_iff_arithmetic_j (K : ℕ) :
    (∀ k ≤ K, (joint k).V.FiniteOptima) ↔ ∀ k ≤ K, ArithmeticJNonDensity k := by
  constructor
  · intro h k hk C _ hg
    have hd := nondense_classes C hg (fun Y _ => Variation.boundsDrops_of_finite (h k hk _ Y.isClosed))
    refine (closure_mono ?_).trans_lt hd
    exact fun _ ht => ⟨ht.1, ht.2.2⟩
  intro h k hk X hX
  exact finite_optima_of_residual_points k (fun m hm =>
    finite_residual_of_j (fun l hl => h l ((hl.trans hm).trans hk))) hX

end
end ZilberPink.Legendre.HeckeExcess.Orbit

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp AffineLine ModularValuation
open PrimeChart.ArithmeticProjection (Invariant Algebraic)
noncomputable section
variable {k : ℕ}

private theorem algebraic_separator (C : Subvariety (target k).X) (S : Set (target k).X)
    (hs : S ⊆ (C : Set (target k).X)) (ha : ∀ x ∈ S, ∀ i, IsAlgebraic ℚ (tupleJ x i)) :
    closure S ⊂ (C : Set (target k).X) ↔ ∃ P : PrimeChart.Pol k, Algebraic P ∧
      (∃ x ∈ (C : Set (target k).X), MvPolynomial.eval (tupleJ x) P ≠ 0) ∧
      ∀ x ∈ S, MvPolynomial.eval (tupleJ x) P = 0 := by
  constructor
  · intro hd
    let M : ProjectiveModel (target k).X (k+1) := (target k).M
    have he (x : (target k).X) : M.rep x 0 ≠ 0 := AffinePrincipal.nonzero 1 x
    obtain ⟨b, hb⟩ := C.isIrreducible.nonempty
    have hj : ∃ x ∈ (C : Set (target k).X), M.rep x 0 ≠ 0 := ⟨b, hb, he b⟩
    obtain ⟨q, hq, hv⟩ := M.exists_chart_separator hj isClosed_closure hd.not_ge
    rw [M.mem_chartPrime] at hq
    push Not at hq
    obtain ⟨x, hx, _, hx'⟩ := hq
    let Q := MvPolynomial.finSuccEquiv ℂ k q
    have hchart (y : (target k).X) : M.chart 0 y = Fin.cons 1 (tupleJ y) := by
      change (AffinePrincipal.model 1).chart 0 y = Fin.cons 1 (AffinePrincipal.back 1 y).val
      rw [←AffinePrincipal.chart_into, AffinePrincipal.into_back]
    have hq' (y : (target k).X) : MvPolynomial.eval (tupleJ y) (Q.eval 1) = MvPolynomial.eval (M.chart 0 y) q := by
      rw [hchart, ← (MvPolynomial.finSuccEquiv ℂ k).symm_apply_apply q, PrimeChart.eval_cons]
      change MvPolynomial.eval _ (Q.eval 1) = Q.eval₂ (MvPolynomial.eval _) 1
      simp
    have hi : Invariant (tupleJ '' S) := by
      rintro σ _ ⟨y, hy, rfl⟩
      have h : σ ∘ tupleJ y = tupleJ y := funext fun i => σ.fix (ha y hy i)
      rw [h]
      exact mem_image_of_mem _ hy
    obtain ⟨P, hP, hz, hn⟩ := hi.separator (f := Q.eval 1) (by
      rintro _ ⟨y, hy, rfl⟩
      exact (hq' y).trans (hv y (subset_closure hy) (he y))) (x := tupleJ x) ((hq' x).trans_ne hx')
    exact ⟨P, hP, ⟨x, hx, hn⟩, fun y hy => hz _ (mem_image_of_mem _ hy)⟩
  rintro ⟨P, _, ⟨x, hx, hn⟩, hv⟩
  exact lt_iff_le_not_ge.mpr ⟨closure_minimal hs C.isClosed, fun he =>
    hn (closure_minimal hv (AffinePrincipal.closed_zero _ one_ne_zero P) (he hx))⟩

/-- A single polynomial over the algebraic numbers per affine input
suffices. No estimate on its degree or coefficients is required. -/
theorem arithmetic_j_iff_polynomial (k : ℕ) :
    ArithmeticJNonDensity k ↔ ∀ C : Subvariety (target k).X,
      Chow.DefinedOverAlgebraics (target k).M.chow (C : Set (target k).X) →
      (∃ y ∈ (C : Set (target k).X), (jClasses y).ncard = k) →
      ∃ P : PrimeChart.Pol k, Algebraic P ∧
        (∃ x ∈ (C : Set (target k).X), MvPolynomial.eval (tupleJ x) P ≠ 0) ∧
        ∀ x ∈ (C : Set (target k).X), (∀ i, IsAlgebraic ℚ (tupleJ x i)) →
          ((jClasses x).ncard : ℤ) < k - sdim C → MvPolynomial.eval (tupleJ x) P = 0 := by
  have he (C : Subvariety (target k).X) := algebraic_separator C
    {x ∈ (C : Set (target k).X) | (∀ i, IsAlgebraic ℚ (tupleJ x i)) ∧ ((jClasses x).ncard : ℤ) < k - sdim C}
    (fun x hx => hx.1) (fun x hx => hx.2.1)
  simp only [mem_setOf_eq, and_imp] at he
  exact ⟨fun h C ha hg => (he C).mp (h C ha hg), fun h C ha hg => (he C).mpr (h C ha hg)⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit
