import ZilberPink.RationalCurves.Finiteness

/-!
# Two modular conditions on a rationally parametrized curve

The two unordered pairs may have one slot in common. CM values
and equalities of values at individual parameters are allowed.
-/

namespace ZilberPink.Legendre.ModularValuation.RationalImage

open Set Polynomial Coordinates Factors DisjointCusp TriangleCusp AffineLine ModelObj IncidenceCount
noncomputable section

variable {k : ℕ}

/-- Two different unordered pairs of indices satisfy Hecke relations. -/
def TwoMatches (u : Fin k → ℂ) : Prop :=
  ∃ i j l m, i < j ∧ l < m ∧ (i,j) ≠ (l,m) ∧ relatedJ (u i) (u j) ∧ relatedJ (u l) (u m)

/-- Two CM slots, a CM slot and a Hecke match, or two Hecke
matches. If the CM slot is in the matched pair, both slots are CM. -/
def TwoConditions (u : Fin k → ℂ) : Prop :=
  (∃ i j, i ≠ j ∧ u i ∈ Andre.singular ∧ u j ∈ Andre.singular) ∨
  (∃ i j l, j < l ∧ u i ∈ Andre.singular ∧ relatedJ (u j) (u l)) ∨
  TwoMatches u

/-- Two slots can be removed while retaining a representative of
every non-CM class. -/
private theorem two_losses {x : (power k).X} (h : TwoConditions (invariant x)) :
    (joint k).V.pointOrbitRank x + 2 ≤ (k:ℤ) := by
  let u := values (origin.slot line k) x
  let c (i : Fin k) := {a | PeriodMatch (u i) (u a)}
  let removable (a d : Fin k) := u a ∈ exceptional ∨ ∃ b, b ≠ a ∧ b ≠ d ∧ c a = c b
  have cm (i : Fin k) (hi : invariant x i ∈ Andre.singular) : u i ∈ exceptional := by
    have hu : u i ≠ 0 ∧ u i ≠ 1 := by simpa [twice] using coord_notMem (origin.slot line k i x)
    obtain ⟨z,⟨hz,hq⟩,he⟩ := hi
    exact (exceptional_iff_singular_modulus hu.1 hu.2).mpr ⟨z,hz,hq,he.symm⟩
  have core : ∃ a d, a ≠ d ∧ removable a d ∧ removable d a := by
    rcases h with ⟨i,j,hij,hi,hj⟩ | ⟨i,j,l,hjl,hi,he⟩ | ⟨i,j,l,m,hij,hlm,hn,ha,hb⟩
    · exact ⟨i,j,hij,.inl (cm i hi),.inl (cm j hj)⟩
    · have h := cm i hi
      have hm : PeriodMatch (u j) (u l) := (matched_iff x j l).mpr he
      by_cases h₁ : i = j
      · subst i
        exact ⟨j,l,hjl.ne,.inl h,.inl (IsogenyHeight.exceptional_of_match h (coord_notMem _) hm)⟩
      by_cases h₂ : i = l
      · subst i
        exact ⟨l,j,hjl.ne',.inl h,.inl (IsogenyHeight.exceptional_of_match h (coord_notMem _) (Related.symm hm))⟩
      exact ⟨i,j,h₁,.inl h,.inr ⟨l,hjl.ne',Ne.symm h₂,(same_class_iff (periods u) ..).mpr hm⟩⟩
    have e : c i = c j := (same_class_iff (periods u) ..).mpr ((matched_iff x i j).mpr ha)
    have e' : c l = c m := (same_class_iff (periods u) ..).mpr ((matched_iff x l m).mpr hb)
    have ex {i j l m : Fin k} (hi : i < j) (hj : l < m) (hn : (i,j) ≠ (l,m)) (he : c i = c j) :
        ∃ a b, a ≠ b ∧ a ∉ ({l,m} : Set _) ∧ a ∈ ({i,j} : Set _) ∧ b ∈ ({i,j} : Set _) ∧ c a = c b := by
      simp only [mem_insert_iff,mem_singleton_iff,not_or]
      by_cases h : i ≠ l ∧ i ≠ m
      · exact ⟨i,j,hi.ne,h,.inl rfl,.inr rfl,he⟩
      have hh : j ≠ l ∧ j ≠ m := by simp only [ne_eq,Prod.mk.injEq] at hn;omega
      exact ⟨j,i,hi.ne',hh,.inr rfl,.inl rfl,he.symm⟩
    obtain ⟨a,b,hab,ha,ha',hb,e⟩ := ex hij hlm hn e
    obtain ⟨d,f,hdf,hd,hd',hf,e'⟩ := ex hlm hij hn.symm e'
    have had : a ≠ d := fun he => hd (he ▸ ha')
    have hbd : b ≠ d := fun he => hd (he ▸ hb)
    have hfa : f ≠ a := fun he => ha (he ▸ hf)
    exact ⟨a,d,had,.inr ⟨b,hab.symm,hbd,e⟩,.inr ⟨f,hdf.symm,hfa,e'⟩⟩
  obtain ⟨a,d,had,ha,hd⟩ := core
  let T := ({a,d} : Set (Fin k))ᶜ
  have hs : parameterClasses u ⊆ c '' T := by
    rintro _ ⟨v,hv,rfl⟩
    by_cases h : v = a
    · subst v
      obtain ⟨b,hba,hbd,he⟩ := ha.resolve_left hv
      exact ⟨b,by simp [T,hba,hbd],he.symm⟩
    by_cases h' : v = d
    · subst v
      obtain ⟨b,hbd,hba,he⟩ := hd.resolve_left hv
      exact ⟨b,by simp [T,hba,hbd],he.symm⟩
    exact ⟨v,by simp [T,h,h'],rfl⟩
  have hc := (ncard_le_ncard hs).trans (ncard_image_le (toFinite T))
  unfold T at hc
  rw [ncard_compl,ncard_pair had,Nat.card_fin] at hc
  rw [rank_ordinary]
  change ((parameterClasses u).ncard:ℤ) + 2 ≤ k
  omega

private theorem finite_value {r : ComplexRatio} (hr : 0 < r.degree) (a : ℂ) :
    {t | r.value t a}.Finite := by
  apply (finite_setOf_isRoot (nonzero_pencil r.coprime hr a)).subset
  rintro t ⟨hn,he⟩
  change (r.num-C a*r.den).eval t = 0
  rw [eval_sub,eval_mul,eval_C,sub_eq_zero]
  exact (div_eq_iff hn).mp he.symm

set_option maxHeartbeats 600000 in
/-- Finitely many good affine parameters support two modular conditions. For each
pair, independence means no fixed positive determinant works identically.
The numerator and denominator can have arbitrary complex coefficients. -/
theorem finite_two_conditions (f : Fin k → ComplexRatio) (hp : ∀ i, 0 < (f i).degree)
    (hi : ∀ i j, i ≠ j → (f i).separate (f j)) :
    {t : ℂ | (∀ i, (f i).den.eval t ≠ 0) ∧
      TwoConditions (fun i => (f i).num.eval t / (f i).den.eval t)}.Finite := by
  let v := fraction (fun i => (f i).num) (fun i => (f i).den)
  let S := {t | (∀ i, (f i).den.eval t ≠ 0) ∧ TwoConditions (v t)}
  change S.Finite
  rcases S.eq_empty_or_nonempty with he|⟨t,ht⟩
  · rw [he];exact finite_empty
  have hd (i) : (f i).den ≠ 0 := fun e => ht.1 i (by rw [e,eval_zero])
  have hw : Nonempty (Fin k) := by
    rcases ht.2 with ⟨a,_⟩ | ⟨a,_⟩ | ⟨a,_⟩ <;> exact ⟨a⟩
  let a := Classical.choice hw
  have level (i j : Fin k) (hn : i ≠ j) (N : ℕ) (hN : 0 < N) :
      {t ∈ S | CM.Correspondence N (v t i) (v t j)}.Finite := by
    have he := ComplexRatio.finite_level (hi i j hn) hN
    apply (he.biUnion (fun p _ => finite_value (hp i) p.1)).subset
    rintro u ⟨hu,hv⟩
    exact mem_iUnion₂.mpr ⟨(v u i,v u j),⟨⟨u,⟨hu.1 i,rfl⟩,⟨hu.1 j,rfl⟩⟩,hv⟩,hu.1 i,rfl⟩
  let C := curve f hd
  have hC := rational_curve f hd
  let A := invariants k ⁻¹' (C : Set (target k).X)
  let g := regular_invariants k
  have hA : IsClosed A := C.isClosed.preimage g.continuous
  let D (Y : Subvariety (power k).X) := {t ∈ S | ∃ x ∈ (Y : Set _), invariant x = v t}
  have lift (Y : Subvariety (power k).X) (hY : Y ∈ inside A) : (D Y).Finite := by
    obtain ⟨x,_,p,hr⟩ := (ordinary_decomposition k).domain_pattern (origin.slot_regular line k) Y
    by_cases hc : ∃ i, values (origin.slot line k) x i ∈ exceptional
    · obtain ⟨i,hc⟩ := hc
      apply (finite_value (hp i) (invariant x i)).subset
      rintro t ⟨ht,y,hy,he⟩
      exact ⟨ht.1 i,(congrArg jInvariant (p.fixed i hc y hy)).symm.trans (congrFun he i)⟩
    by_cases hm : ∃ i j, i ≠ j ∧ PeriodMatch (values (origin.slot line k) x i) (values (origin.slot line k) x j)
    · obtain ⟨i,j,hn,hm⟩ := hm
      obtain ⟨G,hG,hG'⟩ := p.curve i j hm
      obtain ⟨N,hN,hull⟩ := PeriodSquare.Graph.exists_atDet hG
      apply (level i j hn N hN).subset
      rintro t ⟨ht,y,hy,he⟩
      have hh := hull (hG' y hy)
      change CM.Correspondence N (invariant y i) (invariant y j) at hh
      rw [he] at hh
      exact ⟨ht,hh⟩
    have hf : Free (values (origin.slot line k) x) :=
      ⟨fun i h => hc ⟨i,h⟩,fun i j hn h => hm ⟨i,j,hn,h⟩⟩
    rw [hf.rank,Nat.card_fin] at hr
    have he : g.imageClosure Y ≤ C := closure_minimal (image_subset_iff.mpr hY) C.isClosed
    have hd' := ((sdim_strictMono (target k).smooth.1).monotone he).trans hC.1
    rw [g.dimension_of_finite_fiberIn Y (fun x => (finite_invariants k x).subset inter_subset_right)] at hd'
    have hz := (curve_iff (joint k).V Y hd').mp (hC.finite_over hY)
    apply (hz.biUnion fun y _ => finite_value (hp a) (invariant y a)).subset
    rintro t ⟨ht,y,hy,he⟩
    refine mem_iUnion₂.mpr ⟨y,⟨hy,?_⟩,ht.1 a,congrFun he a⟩
    have hh := two_losses (x:=y) (by rw [he];exact ht.2)
    rw [Variation.source_defect_sdim,hr]
    omega
  letI := (power k).M.noetherian
  letI := (power k).M.t1
  apply ((finite_maximalMembers_inside hA).biUnion (fun Y hY => lift Y hY.1)).subset
  intro t ht
  obtain ⟨x,hx⟩ := HeckeExcess.surjective_invariants k (v t)
  have h : invariants k x ∈ (C : Set _) :=
    contains f hd _ ⟨t,fun i => ⟨ht.1 i,congrFun hx i⟩⟩
  obtain ⟨Y,hY,hy⟩ := exists_maximal_inside hA (show ZilberPink.point x ∈ inside A from singleton_subset_iff.mpr h)
  exact mem_iUnion₂.mpr ⟨Y,hY,ht,x,hy rfl,hx⟩

theorem finite_two_matches (f : Fin k → ComplexRatio) (hp : ∀ i, 0 < (f i).degree)
    (hi : ∀ i j, i ≠ j → (f i).separate (f j)) :
    {t : ℂ | (∀ i, (f i).den.eval t ≠ 0) ∧
      TwoMatches (fun i => (f i).num.eval t / (f i).den.eval t)}.Finite :=
  (finite_two_conditions f hp hi).subset fun _ h => ⟨h.1,.inr (.inr h.2)⟩

end
end ZilberPink.Legendre.ModularValuation.RationalImage
