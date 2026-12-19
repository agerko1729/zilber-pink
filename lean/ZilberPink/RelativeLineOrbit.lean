import ZilberPink.RelativeLineComparison

/-!
# Independence of finite character orbits from the choice of pointed spread

Pullback along a regular map preserves finiteness. When
the map is surjective on fundamental groups it also
reflects finiteness. The parameter spaces of the two
given spreads need not be related in advance.
-/

namespace ZilberPink.Coordinates.FaithfulSpread

open ProjectiveModel Set Function Arithmetic
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
  {z : A.X} (D : FaithfulSpread A z) (E : FaithfulSpread B (f z)) {K : Type}

def HasFiniteOrbit (χ : A.M.Loops z → K) : Prop := (traceOrbit D.splitExact.conjugation χ).Finite

namespace Comparison

variable {D E} (H : Comparison (f := f) D E) (χ : B.M.Loops (f z) → K)

theorem orbit_eq : traceOrbit D.splitExact.conjugation (χ ∘ hf.loops z) =
    (fun ψ => ψ ∘ hf.loops z) '' traceOrbit (E.splitExact.conjugation.comp H.totalMap) χ := by
  have he (g : D.total) : χ ∘ hf.loops z ∘ D.splitExact.conjugation g =
      χ ∘ E.splitExact.conjugation (H.totalMap g) ∘ hf.loops z :=
    funext fun a => congrArg χ (H.intertwines hf g a)
  exact Subset.antisymm (by rintro _ ⟨g,rfl⟩; exact ⟨_,mem_range_self g,(he g).symm⟩)
    (by rintro _ ⟨_,⟨g,rfl⟩,rfl⟩; exact ⟨g,he g⟩)

include H in
theorem pull (h : E.HasFiniteOrbit χ) : D.HasFiniteOrbit (χ ∘ hf.loops z) := by
  rw [HasFiniteOrbit,H.orbit_eq hf]
  apply Set.Finite.image
  exact h.subset (by rintro _ ⟨g,rfl⟩; exact ⟨H.totalMap g,rfl⟩)

include H in
theorem orbit_iff (hs : Surjective (hf.loops z)) : D.HasFiniteOrbit (χ ∘ hf.loops z) ↔ E.HasFiniteOrbit χ := by
  refine ⟨fun h => (finite_traceOrbit_iff_pull _ _ H.totalMap (H.finite hf hs)).mpr ?_,H.pull hf χ⟩
  rw [HasFiniteOrbit,H.orbit_eq hf] at h
  have hi : Injective (fun ψ : B.M.Loops (f z) → K => ψ ∘ hf.loops z) := by
    intro u v he
    funext b
    obtain ⟨a,rfl⟩ := hs b
    exact congrFun he a
  exact h.of_finite_image hi.injOn

private theorem id_loops (a : A.M.Loops z) : A.M.regular_id.loops z a = a := by
  obtain ⟨γ,h⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  rfl

theorem id_iff {D' : FaithfulSpread A z} (L : Comparison (f := id) D D') (t : A.M.Loops z → K) :
    D.HasFiniteOrbit t ↔ D'.HasFiniteOrbit t := by
  have hi : Surjective (A.M.regular_id.loops z) := fun a => ⟨a,id_loops a⟩
  have he : t ∘ A.M.regular_id.loops z = t := funext fun a => congrArg t (id_loops a)
  exact (iff_of_eq (congrArg D.HasFiniteOrbit he.symm)).trans (L.orbit_iff A.M.regular_id t hi)

end Comparison

theorem hasFiniteOrbit_of_pull (χ : B.M.Loops (f z) → K) (h : E.HasFiniteOrbit χ) :
    D.HasFiniteOrbit (χ ∘ hf.loops z) := by
  obtain ⟨L,⟨g⟩,⟨k⟩⟩ := common_comparison hf D E
  exact (g.id_iff _).mp (k.pull hf χ h)

theorem hasFiniteOrbit_iff_pull (χ : B.M.Loops (f z) → K) (hs : Surjective (hf.loops z)) :
    D.HasFiniteOrbit (χ ∘ hf.loops z) ↔ E.HasFiniteOrbit χ := by
  obtain ⟨L,⟨g⟩,⟨k⟩⟩ := common_comparison hf D E
  exact (g.id_iff _).symm.trans (k.orbit_iff hf χ hs)

theorem hasFiniteOrbit_iff (D' : FaithfulSpread A z) (χ : A.M.Loops z → K) :
    D.HasFiniteOrbit χ ↔ D'.HasFiniteOrbit χ := by
  obtain ⟨L,⟨g⟩,⟨k⟩⟩ := common_comparison A.M.regular_id D D'
  exact (g.id_iff _).symm.trans (k.id_iff χ)

theorem finiteTraceOrbit_iff {r : ℕ} (D' : FaithfulSpread A z) (V : Variation A.M r) :
    D.FiniteTraceOrbit V ↔ D'.FiniteTraceOrbit V :=
  D.hasFiniteOrbit_iff D' (matrixTrace (matrices V ℚ))

theorem finiteTraceOrbit_iff_pull {r : ℕ} (V : Variation B.M r) (hs : Surjective (hf.loops z)) :
    D.FiniteTraceOrbit (V.pullback hf) ↔ E.FiniteTraceOrbit V := by
  have he : matrixTrace (matrices (z := z) (V.pullback hf) ℚ) = matrixTrace (matrices (z := f z) V ℚ) ∘ hf.loops z := by
    unfold matrices
    rw [V.integerPiMatrices_pullback hf]
    rfl
  unfold FiniteTraceOrbit
  rw [he]
  exact hasFiniteOrbit_iff_pull hf D E _ hs

end
end ZilberPink.Coordinates.FaithfulSpread
