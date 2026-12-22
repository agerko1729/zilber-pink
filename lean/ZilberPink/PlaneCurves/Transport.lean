import ZilberPink.ModularCurves.Matches

/-!
# Bounding the Hecke determinant by a moving invariant

On a complex curve the degree and height of a moving invariant
control those of any two algebraic invariants. Obtain a field
for the pair, then apply the determinant bound in that field.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
open Precision Precision.LineApprox Separation
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i : Fin k}

private theorem invariant_cost (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) (j : Fin k) :
    ∃ (C : ℕ) (E : Set (power k).X), E.Finite ∧ ∀ x ∈ (Y : Set (power k).X), x ∉ E →
      IsAlgebraic ℚ (invariant x j) → ∀ d h : ℕ,
      Locus.ArithmeticCost (fun _ : Fin 1 => invariant x i) d h →
      Locus.ArithmeticCost (fun _ : Fin 1 => invariant x j) (C*d) (C*(1+h)) := by
  obtain ⟨L⟩ := (power k).exists_smoothPiece Y
  have hr : L.regular.imageClosure (whole L.B.X) = Y := by
    apply SetLike.coe_injective
    change closure (L.val '' univ) = _
    rw [image_univ,L.closure_range]
  have hp : sdim (whole L.B.X) ≤ 1 := by
    rw [←L.regular.sdim_imageClosure_eq_of_injOn _ L.embedding.injective.injOn,hr]
    exact hd
  have hc : ((Y : Set (power k).X) ∩ L.Uᶜ).Finite := by
    apply (power k).M.finite_proper_curve hd (Y.isClosed.inter L.isOpen.isClosed_compl) inter_subset_left
    obtain ⟨x,hx,hy⟩ := L.nonempty
    exact fun h => (h hy).2 hx
  let g := fun i => (regular_jMap.comp (origin.slot_regular line k i)).comp L.regular
  have hn (v : ℂ) : {t : L.B.X | invariant (L.val t) i = v}.Finite := by
    apply ((finite_invariant_fiber hd hi v).preimage L.embedding.injective.injOn).subset
    exact fun t ht => ⟨(L.range_val.subset (mem_range_self t)).2,ht⟩
  obtain ⟨C,E,hE,h⟩ := curve_scalar_cost (B:=L.B) (g j) (g i) hp hn
  refine ⟨C,L.val '' E ∪ ((Y : Set (power k).X) ∩ L.Uᶜ),(hE.image _).union hc,fun x hx he => ?_⟩
  obtain ⟨t,rfl⟩ := L.range_val.symm.subset ⟨by_contra fun h => he (.inr ⟨hx,h⟩),hx⟩
  exact h t fun h => he (.inl (mem_image_of_mem L.val h))

private theorem binary_iff {K : IntermediateField ℚ ℂ} [NumberField K] (s : K) (m : ℕ) :
    HeightLE s m ↔ absoluteHeight s ≤ (m:ℝ)*Real.log 2 := by
  rw [HeightLE,absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),mul_right_comm]

private theorem cost_of_scalar (K : IntermediateField ℚ ℂ) [NumberField K] (s : K) :
    ∃ h : ℕ, (h:ℝ)*Real.log 2 ≤ absoluteHeight s + 1 ∧
      Locus.ArithmeticCost (fun _ : Fin 1 => (s:ℂ)) (Module.finrank ℚ Gaussian.field*Module.finrank ℚ K) h := by
  have hs : 0 ≤ absoluteHeight s := by unfold absoluteHeight;positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let h := ⌈absoluteHeight s/Real.log 2⌉₊
  have hm : absoluteHeight s ≤ (h:ℝ)*Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  let J := Gaussian.field ⊔ K
  have : NumberField J := NumberField.of_module_finite ℚ J
  refine ⟨h,?_,J,inferInstance,le_sup_left,fun _ => (show K ≤ J from le_sup_right) s.property,
    IntermediateField.finrank_sup_le _ _,?_⟩
  · have ht := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hs hl.le)).le hl.le
    rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at ht
    exact ht.trans (add_le_add_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) _)
  intro L _ he v hv i
  let g := (IntermediateField.inclusion ((show K ≤ J from le_sup_right).trans he)).toRingHom
  have hi : v i = g s := Subtype.ext (congrFun hv i)
  rwa [binary_iff,hi,absoluteHeight_map]

private theorem pair_cost {u v : ℂ} {d h : ℕ}
    (hu : Locus.ArithmeticCost (fun _ : Fin 1 => u) d h)
    (hv : Locus.ArithmeticCost (fun _ : Fin 1 => v) d h) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (x y : L),
      (x:ℂ) = u ∧ (y:ℂ) = v ∧ Module.finrank ℚ L ≤ d^2 ∧
      absoluteHeight x ≤ (h:ℝ)*Real.log 2 ∧ absoluteHeight y ≤ (h:ℝ)*Real.log 2 := by
  have hw : Locus.ArithmeticCost ![u,v] (d^2) h := by
    apply Locus.ArithmeticCost.of_coordinates (by decide)
    intro i
    fin_cases i
    · exact hu
    exact hv
  obtain ⟨L,hL,_,hm,hdeg,hh⟩ := hw
  letI := hL
  let w := fun i => (⟨_,hm i⟩ : L)
  exact ⟨L,hL,w 0,w 1,rfl,rfl,hdeg,(binary_iff _ _).mp (hh L le_rfl w rfl 0),
    (binary_iff _ _).mp (hh L le_rfl w rfl 1)⟩

/-- On a fixed complex curve a moving coordinate controls the
determinant of a match between any two algebraic invariants. -/
theorem curve_index (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) (u v : Fin k) :
    ∃ (A : ℝ) (b : ℕ) (E : Set (power k).X), 1 ≤ A ∧ E.Finite ∧
      ∀ x ∈ (Y : Set (power k).X), x ∉ E → IsAlgebraic ℚ (invariant x u) → IsAlgebraic ℚ (invariant x v) →
      relatedJ (invariant x u) (invariant x v) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K), (s:ℂ) = invariant x i →
        ∃ N : ℕ, 0 < N ∧ CM.Correspondence N (invariant x u) (invariant x v) ∧
          (N:ℝ) ≤ (A*(Module.finrank ℚ K:ℝ)*(1+absoluteHeight s))^b := by
  obtain ⟨D,E,hE,h₁⟩ := invariant_cost hd hi u
  obtain ⟨F,G,hG,h₂⟩ := invariant_cost hd hi v
  obtain ⟨B,b,hB,hb⟩ := IsogenyHeight.correspondence_cost
  let M := max D F
  let L := M*Module.finrank ℚ Gaussian.field
  let A := 1+B*(L:ℝ)^2*(2+4*(M:ℝ))
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨A,2*b,E ∪ G,hA,hE.union hG,fun x hx he hu hv hr K _ s hs => ?_⟩
  obtain ⟨h,hh,hc⟩ := cost_of_scalar K s
  rw [hs] at hc
  have ht (j : Fin k) (c : ℕ) (hle : c ≤ M)
      (hc : Locus.ArithmeticCost (fun _ : Fin 1 => invariant x j)
        (c*(Module.finrank ℚ Gaussian.field*Module.finrank ℚ K)) (c*(1+h))) :
      Locus.ArithmeticCost (fun _ : Fin 1 => invariant x j) (L*Module.finrank ℚ K) (M*(1+h)) := by
    apply hc.mono _ (Nat.mul_le_mul_right _ hle)
    unfold L
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ hle
  obtain ⟨J,hJ,y,z,hy,hz,hdeg,hp,hq⟩ := pair_cost
    (ht u D (le_max_left ..) (h₁ x hx (fun h => he (.inl h)) hu _ _ hc))
    (ht v F (le_max_right ..) (h₂ x hx (fun h => he (.inr h)) hv _ _ hc))
  letI := hJ
  obtain ⟨N,hN,hn,hle⟩ := hb J y z (by rw [hy,hz];exact hr)
  refine ⟨N,hN,by rwa [hy,hz] at hn,hle.trans ?_⟩
  let H := 1+absoluteHeight s
  let d : ℝ := Module.finrank ℚ K
  have hH : 1 ≤ H := le_add_of_nonneg_right (by unfold absoluteHeight;positivity)
  have hd' : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hl : (Module.finrank ℚ J:ℝ) ≤ ((L:ℝ)*d)^2 := by unfold d;exact_mod_cast hdeg
  have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ha : (↑(M*(1+h)):ℝ)*Real.log 2 ≤ (M:ℝ)*(2*H) := by
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold H at hH ⊢
    linarith
  have he : 2+absoluteHeight y+absoluteHeight z ≤ (2+4*(M:ℝ))*H := by
    linarith only [hp.trans ha,hq.trans ha,hH]
  have hpos : 0 ≤ 2+absoluteHeight y+absoluteHeight z := by unfold absoluteHeight;positivity
  rw [pow_mul]
  apply pow_le_pow_left₀ (by positivity) _ b
  calc
    _ ≤ B*((L:ℝ)*d)^2*((2+4*(M:ℝ))*H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) he hpos (by positivity)
    _ = (B*(L:ℝ)^2*(2+4*(M:ℝ)))*(d^2*H) := by ring
    _ ≤ A*(d^2*H) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
    _ ≤ A*(d^2*H)*(A*H) := le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hA hH)
    _ = (A*d*H)^2 := by ring

end
end ZilberPink.Legendre.ModularValuation

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
open Precision Precision.LineApprox Separation
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X} {i : Fin k}

/-- A uniform bound, including the finite exceptional set by enlarging
the constant. Algebraicity of the second endpoint follows from the match. -/
theorem curve_index_all (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) (u v : Fin k) :
    ∃ (A : ℝ) (b : ℕ), 1 ≤ A ∧
      ∀ x ∈ (Y : Set (power k).X), IsAlgebraic ℚ (invariant x u) →
      relatedJ (invariant x u) (invariant x v) →
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s : K), (s:ℂ) = invariant x i →
        ∃ N : ℕ, 0 < N ∧ CM.Correspondence N (invariant x u) (invariant x v) ∧
          (N:ℝ) ≤ (A*(Module.finrank ℚ K:ℝ)*(1+absoluteHeight s))^b := by
  obtain ⟨B,b,E,hB,hE,h⟩ := curve_index hd hi u v
  let S := {x ∈ E | relatedJ (invariant x u) (invariant x v)}
  have : Finite S := (hE.subset (show S ⊆ E from fun _ h => h.1)).to_subtype
  choose n hn hn' using fun t : S => t.property.2
  obtain ⟨m,hm⟩ := Finite.exists_le n
  let A := max B (m:ℝ)
  have hA : 1 ≤ A := hB.trans (le_max_left ..)
  refine ⟨A,b+1,hA,fun x hx hu hr K _ s hs => ?_⟩
  let d : ℝ := Module.finrank ℚ K
  let H := 1+absoluteHeight s
  have hd' : 1 ≤ d := Nat.one_le_cast.mpr Module.finrank_pos
  have hH : 1 ≤ H := le_add_of_nonneg_right (by unfold absoluteHeight;positivity)
  have ha : A ≤ A*d*H := (le_mul_of_one_le_right (by positivity) hd').trans
    (le_mul_of_one_le_right (by positivity) hH)
  by_cases he : x ∈ E
  · let t : S := ⟨x,he,hr⟩
    refine ⟨n t,hn t,hn' t,(Nat.cast_le.mpr (hm t)).trans ((le_max_right B (m:ℝ)).trans (ha.trans ?_))⟩
    simpa only [pow_one] using pow_le_pow_right₀ (hA.trans ha) (show 1 ≤ b+1 by omega)
  have hv := IsogenyHeight.algebraic_of_correspondence hu hr.choose_spec.1 hr.choose_spec.2
  obtain ⟨N,hN,hn,hb⟩ := h x hx he hu hv hr K s hs
  refine ⟨N,hN,hn,hb.trans ?_⟩
  exact (pow_le_pow_left₀ (show 0 ≤ B*d*H by positivity) (by gcongr;exact le_max_left ..) b).trans
    (pow_le_pow_right₀ (hA.trans ha) (by omega))

end
end ZilberPink.Legendre.ModularValuation
