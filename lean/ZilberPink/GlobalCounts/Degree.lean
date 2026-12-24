import ZilberPink.GlobalCounts.Hyperplanes
import ZilberPink.UFSubvarietyModel
import ZilberPink.Geometric.Incidence
import ZilberPink.RiemannArithmeticSpecialize
import ZilberPink.FiniteProjectionTest

/-!
# Geometric degree in the given projective embedding

The threshold test for the size of a linear section is constructible.
Simultaneous avoidance gives a finite, nonempty section attaining the
generic truth value of each threshold. Two consecutive thresholds then
suffice for constancy on a single nonempty Zariski open.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set
noncomputable section

private def atLeast (B : ModelObj) (W : Subvariety B.X) {m : ℕ} (v : Rows m B.n) (l : ℕ) : Prop :=
  ∃ x : Fin l → B.X, Function.Injective x ∧ ∀ i, x i ∈ (W : Set B.X) ∩ planes B v

open AffineTest
open private Test.finite_tests from ZilberPink.RiemannArithmeticSpecialize

private theorem generic_test {I : Type} {S : Set (I → ℂ)} (h : Test S) :
    ∃ f : Poly I, f ≠ 0 ∧ ∀ v w, MvPolynomial.eval v f ≠ 0 → MvPolynomial.eval w f ≠ 0 →
      (v ∈ S ↔ w ∈ S) := by
  classical
  obtain ⟨F,hF⟩ := Test.finite_tests h
  let f := ∏ p ∈ F.erase 0, p
  refine ⟨f,Finset.prod_ne_zero_iff.mpr (fun _ hp => (Finset.mem_erase.mp hp).1),fun v w hv hw => ?_⟩
  have he (x) (hx : MvPolynomial.eval x f ≠ 0) (p) (hp : p ∈ F) :
      MvPolynomial.eval x p = 0 ↔ p = 0 := by
    unfold f at hx
    rw [map_prod,Finset.prod_ne_zero_iff] at hx
    exact ⟨fun h => by_contra fun hn => hx p (Finset.mem_erase.mpr ⟨hn,hp⟩) h,fun h => by rw [h,map_zero]⟩
  exact ⟨fun h => hF v h w fun p hp => (he v hv p hp).trans (he w hw p hp).symm,
    fun h => hF w h v fun p hp => (he w hw p hp).trans (he v hv p hp).symm⟩

private theorem cone_test {n : ℕ} {C : Set (Vec n)} (h : AlgebraicCone C) : Test C := by
  obtain ⟨S,rfl⟩ := h.1
  obtain ⟨F,hF⟩ := finite_nonzero_tests (Subtype.val : S → Poly (Fin n))
  refine (Test.forall' fun i : F => Test.zero i.val.val).equiv fun v => ⟨?_,?_⟩
  · intro h p hp
    by_contra hn
    obtain ⟨i,hi,hh⟩ := hF v ⟨p,hp⟩ hn
    exact hh (h ⟨i,hi⟩)
  exact fun h i => h _ i.val.property

/-- Proportionality is tested on the vectors before descending to projective points. -/
private theorem proportional_test {I : Type} [Finite I] {n : ℕ} (p q : Fin n → I) :
    Test {z : I → ℂ | ∃ a : ℂ, z ∘ p = a • (z ∘ q)} := by
  have h : Test {z : I → ℂ | ∃ t : Unit → ℂ, z ∘ p = t () • (z ∘ q)} := by
    apply Test.for_some
    exact Test.tuple_eq (fun j => Expression.proj (Sum.inl (p j) : I ⊕ Unit))
      (fun j => (Expression.proj (Sum.inr () : I ⊕ Unit)).mul (Expression.proj (Sum.inl (q j) : I ⊕ Unit)))
  exact h.equiv fun _ => ⟨fun ⟨a,h⟩ => ⟨a (),h⟩,fun ⟨a,h⟩ => ⟨fun _ => a,h⟩⟩

private theorem atLeast_test (B : ModelObj) (W : Subvariety B.X) (m l : ℕ) :
    Test {v : Rows m B.n | atLeast B W v l} := by
  classical
  let M := B.M.onSubvariety W
  obtain ⟨C,D,hC,hD,hM⟩ := M.locallyClosed
  let T := {u : Vec B.n | u ≠ 0 ∧ u ∈ C \ D}
  have ht : Test T := (Test.tuple_eq (fun i => Expression.proj i) (fun _ => Expression.const 0)).compl.inter
    ((cone_test hC).inter (cone_test hD).compl)
  let I := Fin m × Fin B.n
  let J := Fin l × Fin B.n
  let P := {p : Fin l × Fin l // p.1 ≠ p.2}
  let row (u : Rows l B.n) (i : Fin l) : Vec B.n := fun j => u (i,j)
  let good (v : Rows m B.n) (u : Rows l B.n) :=
    (∀ i, row u i ∈ T ∧ ∀ r, ∑ j, v (r,j) * row u i j = 0) ∧
    ∀ p : P, ¬ ∃ a : ℂ, row u p.val.1 = a • row u p.val.2
  have hs : Test {v | ∃ u, good v u} := by
    apply Test.for_some
    let q (i : Fin l) (j : Fin B.n) : I ⊕ J := Sum.inr (i,j)
    have he (i : Fin l) (r : Fin m) : Test {z : I ⊕ J → ℂ | ∑ j, z (.inl (r,j))*z (q i j) = 0} :=
      Test.eq (Expression.sum fun j => (Expression.proj _).mul (Expression.proj _)) (Expression.const 0)
    exact (Test.forall' fun i => (ht.preimage (fun j => Expression.proj (q i j))).inter (Test.forall' (he i))).inter
      (Test.forall' fun p : P => (proportional_test (q p.val.1) (q p.val.2)).compl)
  refine hs.equiv fun v => ⟨?_,?_⟩
  · rintro ⟨u,hu,hd⟩
    choose x c hc he using fun i => (hM _ (hu i).1.1).mp (hu i).1.2
    refine ⟨fun i => (x i).val,?_,fun i => ⟨(x i).property,fun r => ?_⟩⟩
    · intro i j hij
      by_contra hn
      apply hd ⟨(i,j),hn⟩
      refine ⟨c i * (c j)⁻¹,?_⟩
      change row u i = (c i * (c j)⁻¹) • row u j
      rw [he i,he j,smul_smul,mul_assoc,inv_mul_cancel₀ (hc j),mul_one,Subtype.ext hij]
    have hh := (hu i).2 r
    rw [he i] at hh
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ (c i),← Finset.mul_sum] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hc i)
  rintro ⟨x,hx,hv⟩
  refine ⟨fun p => B.M.rep (x p.1) p.2,fun i => ⟨?_,(hv i).2⟩,?_⟩
  · have hn := B.M.nonzero (x i)
    exact ⟨hn,(hM _ hn).mpr ⟨⟨x i,(hv i).1⟩,1,one_ne_zero,(one_smul ℂ _).symm⟩⟩
  rintro ⟨⟨i,j⟩,hij⟩ ⟨a,ha⟩
  change B.M.rep (x i) = a • B.M.rep (x j) at ha
  have hn : a ≠ 0 := fun h => B.M.nonzero (x i) (by rw [ha,h,zero_smul])
  exact hij (hx (B.M.injective _ _ a hn ha))

/-- For fixed threshold and number of planes the test is constant off a
polynomial hypersurface in the coefficients of the planes. -/
private theorem generic_atLeast (B : ModelObj) (W : Subvariety B.X) (m l : ℕ) :
    ∃ f : Pol m B.n, f ≠ 0 ∧ ∀ v w : Rows m B.n,
      MvPolynomial.eval v f ≠ 0 → MvPolynomial.eval w f ≠ 0 →
      (atLeast B W v l ↔ atLeast B W w l) :=
  generic_test (atLeast_test B W m l)

end
end ZilberPink.Coordinates.LinearDegree

/-!
# Degree by generic linear sections

Use the number of distinct points of intersection with dim(W) general
homogeneous hyperplanes. The generic value exists, is finite, positive
and constant off a single proper algebraic hypersurface in row space.
-/

namespace ZilberPink.Coordinates.LinearDegree

open Set
open private CommonCuts.Cuts from ZilberPink.Isolation.Slices
noncomputable section
variable (B : ModelObj) (W : Subvariety B.X) {m : ℕ}

/-- Cardinality of the complementary linear section on a nonempty
Zariski open of the parameter space of the hyperplanes. -/
def HasDegree (d : ℕ) : Prop :=
  ∃ f : Pol (sdim W).toNat B.n, f ≠ 0 ∧ ∀ v, MvPolynomial.eval v f ≠ 0 →
    let S := (W : Set B.X) ∩ planes B v
    S.Finite ∧ S.ncard = d

/-- Geometric degree in the given projective coordinates. -/
def degree : ℕ := sInf {d | HasDegree B W d}

private theorem samples {X : Type} {S : Set X} (hS : S.Finite) :
    ∃ f : Fin S.ncard → X, Function.Injective f ∧ ∀ i, f i ∈ S := by
  letI := hS.fintype
  let e : Fin S.ncard ≃ S := (Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm).symm
  exact ⟨Subtype.val ∘ e,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

private theorem atLeast_of_le (v : Rows m B.n) {d : ℕ}
    (hS : ((W : Set B.X) ∩ planes B v).Finite) (hd : d ≤ ((W : Set B.X) ∩ planes B v).ncard) :
    atLeast B W v d := by
  obtain ⟨f,hi,hf⟩ := samples hS
  exact ⟨f ∘ Fin.castLE hd,hi.comp (Fin.castLE_injective hd),fun i => hf _⟩

private theorem le_of_atLeast (v : Rows m B.n) {d : ℕ}
    (hS : ((W : Set B.X) ∩ planes B v).Finite) (hd : atLeast B W v d) :
    d ≤ ((W : Set B.X) ∩ planes B v).ncard := by
  obtain ⟨f,hi,hf⟩ := hd
  have h := ncard_le_ncard (show range f ⊆ _ from range_subset_iff.mpr hf) hS
  simpa only [ncard_range_of_injective hi,Nat.card_fin] using h

private theorem of_not_atLeast (v : Rows m B.n) {d : ℕ} (h : ¬ atLeast B W v d) :
    ((W : Set B.X) ∩ planes B v).Finite := by
  by_contra he
  obtain ⟨F,hF,hfin,hd⟩ := Set.Infinite.exists_subset_ncard_eq he d
  rw [← hd] at h
  obtain ⟨f,hi,hf⟩ := samples hfin
  exact h ⟨f,hi,fun i => hF (hf i)⟩

private theorem finite_section {A : Set (Subvariety B.X)} {v : Rows m B.n}
    (hv : CommonCuts.Cuts A m (planes B v)) (hw : W ∈ A) (hd : sdim W = m) :
    ((W : Set B.X) ∩ planes B v).Finite := by
  letI := B.M.noetherian
  have hc := W.isClosed.inter hv.1
  let F := maximalMembers (inside ((W : Set B.X) ∩ planes B v))
  have he (Z : Subvariety B.X) (hz : Z ∈ F) : (Z : Set B.X).Finite := by
    obtain ⟨x,hx⟩ := Z.isIrreducible.1
    have hh := hv.2.1 W hw Z (hz.1.trans inter_subset_left) (hz.1.trans inter_subset_right)
    have hl : point x ≤ Z := singleton_subset_iff.mpr hx
    have he := hl.eq_or_lt.resolve_right (fun hi => by
      have ha := sdim_strictMono B.smooth.1 hi
      rw [B.point_dim] at ha
      omega)
    rw [← he]
    exact finite_singleton x
  refine ((finite_maximalMembers_inside hc).biUnion he).subset ?_
  intro x hx
  obtain ⟨Z,hz,ht⟩ := exists_maximal_inside hc
    (show point x ∈ inside _ from singleton_subset_iff.mpr hx)
  exact mem_iUnion₂.mpr ⟨Z,hz,ht rfl⟩

open private exists_planes from ZilberPink.GlobalCounts.Hyperplanes

/-- The least value in the definition is actually attained generically
and is strictly positive. -/
theorem degree_spec : HasDegree B W (degree B W) ∧ 0 < degree B W := by
  let m := (sdim W).toNat
  have hm : sdim W = m := (Int.toNat_of_nonneg (Int.natCast_nonneg _)).symm
  choose f hn hf using generic_atLeast B W m
  obtain ⟨v,hv,hc,ht⟩ := exists_planes B m (countable_singleton W) (countable_range f)
    (by rintro _ ⟨l,rfl⟩; exact hn l)
  have hS := finite_section B W hc (mem_singleton W) hm
  let d := ((W : Set B.X) ∩ planes B v).ncard
  have hlo : atLeast B W v d := atLeast_of_le B W v hS le_rfl
  have hhi : ¬ atLeast B W v (d+1) := fun h => (Nat.lt_succ_self d).not_ge (le_of_atLeast B W v hS h)
  have hd : HasDegree B W d := by
    refine ⟨f d * f (d+1),mul_ne_zero (hn d) (hn (d+1)),?_⟩
    intro w hw
    rw [MvPolynomial.eval_mul] at hw
    have low := (hf d v w (hv _ (mem_range_self d)) (left_ne_zero_of_mul hw)).mp hlo
    have high := mt (hf (d+1) v w (hv _ (mem_range_self _)) (right_ne_zero_of_mul hw)).mpr hhi
    have hh := of_not_atLeast B W w high
    exact ⟨hh,le_antisymm (le_of_not_gt fun hl => high (atLeast_of_le B W w hh hl))
      (le_of_atLeast B W w hh low)⟩
  have hs : HasDegree B W (degree B W) := Nat.sInf_mem (s := {l | HasDegree B W l}) ⟨d,hd⟩
  refine ⟨hs,?_⟩
  obtain ⟨g,hg,h⟩ := hs
  obtain ⟨w,hw,_,ht⟩ := exists_planes B m (countable_singleton W) (countable_singleton g)
    (by rintro _ rfl; exact hg)
  obtain ⟨hW,he⟩ := h w (hw _ (mem_singleton _))
  rw [← he]
  exact (ncard_pos hW).mpr (ht W (mem_singleton _) hm)

/-- Uniqueness follows by avoiding the two exceptional hypersurfaces. -/
theorem HasDegree.eq {d : ℕ} (h : HasDegree B W d) : degree B W = d := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hg'⟩ := (degree_spec B W).1
  obtain ⟨v,hv,_,_⟩ := exists_planes B _ (countable_singleton W) (countable_singleton (g*f))
    (by rintro _ rfl; exact mul_ne_zero hg hf)
  have hn := hv _ (mem_singleton _)
  rw [MvPolynomial.eval_mul] at hn
  exact (hg' v (left_ne_zero_of_mul hn)).2.symm.trans (he v (right_ne_zero_of_mul hn)).2

/-- A complex point has geometric degree one whatever its field of
definition. This degree is distinct from a relative field degree. -/
@[simp] theorem degree_point (x : B.X) : degree B (point x) = 1 := by
  refine HasDegree.eq B (point x) ⟨1,one_ne_zero,?_⟩
  intro v _
  have he : planes B v = univ := by
    apply eq_univ_of_forall
    intro y i
    have h := i.isLt
    have hz := B.point_dim x
    omega
  rw [he, inter_univ]
  exact ⟨finite_singleton _,ncard_singleton _⟩

/-- Deleting a proper closed subset leaves the generic cardinality
unchanged. Take the excluded set to be the boundary when the
ambient member is a projective closure. -/
theorem degree_on_open {D : Set B.X} (hD : IsClosed D) (hne : ¬ (W : Set B.X) ⊆ D) :
    ∃ f : Pol (sdim W).toNat B.n, f ≠ 0 ∧ ∀ v, MvPolynomial.eval v f ≠ 0 →
      let S := ((W : Set B.X) \ D) ∩ planes B v
      S.Finite ∧ S.ncard = degree B W := by
  classical
  letI := B.M.noetherian
  let A := maximalMembers (inside ((W : Set B.X) ∩ D))
  have hA : A.Finite := finite_maximalMembers_inside (W.isClosed.inter hD)
  letI := hA.fintype
  let m := (sdim W).toNat
  choose p hpn hp using fun Z : A => generic_atLeast B Z.val m 1
  obtain ⟨u,hu,hc,_⟩ := exists_planes B m hA.countable (countable_range p)
    (by rintro _ ⟨Z,rfl⟩; exact hpn Z)
  have hn (Z : A) : ¬ atLeast B Z.val u 1 := by
    rintro ⟨x,_,hx⟩
    have hd := hc.2.1 Z.val Z.property (point (x 0))
      (singleton_subset_iff.mpr (hx 0).1) (singleton_subset_iff.mpr (hx 0).2)
    have hl : Z.val < W := lt_iff_le_not_ge.mpr ⟨Z.property.1.trans inter_subset_left,
      fun h => hne (Subset.trans h (Z.property.1.trans inter_subset_right))⟩
    have hh := sdim_strictMono B.smooth.1 hl
    rw [B.point_dim] at hd
    unfold m at hd
    omega
  obtain ⟨g,hg,hg'⟩ := (degree_spec B W).1
  refine ⟨g * ∏ Z, p Z,mul_ne_zero hg (Finset.prod_ne_zero_iff.mpr fun Z _ => hpn Z),?_⟩
  intro v hv
  rw [MvPolynomial.eval_mul,map_prod] at hv
  have hh := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hv)
  have he : ((W : Set B.X) \ D) ∩ planes B v = (W : Set B.X) ∩ planes B v := by
    refine Subset.antisymm (inter_subset_inter_left _ diff_subset) ?_
    rintro x ⟨hx,hv⟩
    refine ⟨⟨hx,fun hd => ?_⟩,hv⟩
    obtain ⟨Z,hz,hxz⟩ := exists_maximal_inside (W.isClosed.inter hD)
      (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx,hd⟩)
    let z : A := ⟨Z,hz⟩
    apply hn z
    refine (hp z u v (hu _ (mem_range_self _)) (hh z (Finset.mem_univ _))).mpr ?_
    exact ⟨fun _ => x,fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨hxz rfl,hv⟩⟩
  rw [he]
  exact hg' v (left_ne_zero_of_mul hv)

end
end ZilberPink.Coordinates.LinearDegree
