import ZilberPink.BBTIndexEmbedding
import ZilberPink.BBTIndexProjection
import ZilberPink.BBTExistLevel
import ZilberPink.BBTQuasiModular
import ZilberPink.RemarkingLevel
import ZilberPink.RemarkingData
import ZilberPink.AlgebraicZilberPink

/-!
# Reduced algebraic period models at every arithmetic level in ranks at most two

The prescribed group itself acts on the domain. A change of lattice
and orientation is used only to construct a finite modular projection.
-/

/-!
## Branched modular projection at any prescribed rank-two arithmetic level
-/

namespace ZilberPink.Coordinates.Variation
open Set Filter Function Legendre DomainQuotient RiemannCover
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M 2) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange 2)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.ArithmeticLevel hs z Γ) (hp : 0 < V.data.p (whole X))

include hs hg hl hp in
theorem exists_rank_two_projection :
    ∃ B : LineProjection (DomainQuotient Γ (V.hodgeDomain z)), ∀ y, Holomorphic univ y B.j := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hg hl.domain
  let W := P.lattice.variation hs
  let G := P.lattice.e.conjugateGroup Γ
  have hW : 0 < W.data.p (whole X) := by rw [show W.data = V.data from P.lattice.data_eq hs]; exact hp
  obtain ⟨S,he⟩ := W.exists_elliptic_change hW z
  have hG : G ≤ Modular.level := fun t ht => (S.mem_modular_iff t).mpr ⟨P.integral t ht,P.isometry t ht⟩
  have hL : W.ArithmeticLevel hs z G := P.lattice.arithmeticLevel hs hl
  have hi : G.relIndex Modular.level ≠ 0 := (hL.2.symm.trans (W.arithmetic_modular_level hs hW z).2).1
  let H := S.e.conjugateGroup G
  have hH : H ≤ Modular.level := (S.e.conjugateGroup_mono hG).trans_eq (conjugate_modular_level he)
  have hi' : H.relIndex Modular.level ≠ 0 := by
    rw [← conjugate_modular_level he,show H = S.e.conjugateGroup G from rfl,S.e.relIndex_conjugateGroup]
    exact hi
  obtain ⟨j,p,hj,ho,hf,hi',ha⟩ := Modular.exists_quasi hH hi'
  let I := S.identification (Γ := G) (Γ' := H) (W.hodgeDomain_eq_univ_of_rank_two hs hW z) rfl rfl
  let E := P.identification.homeo.trans I.homeo
  have hu (x) (hx : j (E x) ∉ p) : ∃ U ∈ 𝓝 x, InjOn (j ∘ E) U := by
    obtain ⟨U,hU,hI⟩ := hi' (E x) hx
    exact ⟨E ⁻¹' U,E.continuous.continuousAt.preimage_mem_nhds hU,fun _ hy _ hz h => E.injective (hI hy hz h)⟩
  refine ⟨⟨j ∘ E,p,hj.comp E.isProperMap,ho.comp E.isOpenMap,fun t => show (E ⁻¹' (j ⁻¹' {t})).Finite from
    (hf t).preimage E.injective.injOn,hu⟩,?_⟩
  intro y
  have hy : Holomorphic univ (P.identification.homeo y) (j ∘ I.homeo) :=
    S.pullback (E := I) (fun _ => rfl) (ha _)
  exact P.acts.pullback (fun _ _ => mem_univ _) rfl hy

end
end ZilberPink.Coordinates.Variation

/-! ## Algebraic period models and the rank-two bound -/

namespace ZilberPink.Coordinates

noncomputable section
namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.ArithmeticLevel hs z Γ)

include hl in
theorem exists_factor_of_rank_le_two (hr : r ≤ 2) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
      (F : V.AlgebraicPeriodFactor hs hg N), DenseRange F.f := by
  by_cases h : 0 < V.data.p (whole X)
  · have hh : r = 2 := by
      obtain ⟨i,j,hij⟩ := V.adjacent_of_positive_period h
      have hn : i.val ≠ j.val := by
        intro he
        rw [Fin.ext he] at hij
        omega
      omega
    subst r
    have ha := V.domain_le_one_low_rank (by decide) (whole X)
    have hp := V.period_le_domain (whole X)
    obtain ⟨B,hB⟩ := V.exists_rank_two_projection hs hg hl h
    exact V.exists_factor_of_projection hs hg hl.domain (by omega) B hB
  have hp : V.data.p (whole X) = 0 := le_antisymm (le_of_not_gt h) (Int.natCast_nonneg _)
  obtain ⟨F,hF⟩ := V.exists_pointFactor hs hg hl.domain hp
  exact ⟨_,inferInstance,inferInstance,_,_,F,hF⟩

end Variation

/-- Both the model existence and the finiteness assertion for every
dominant model, with the quantifiers of `AlgebraicZilberPink` in low rank. -/
theorem algebraicZilberPink_rank_le_two (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ) (hr : r ≤ 2) :
    (∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f) ∧
    ∀ (T : Type) [TopologicalSpace T] [IrreducibleSpace T] (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f →
      FiniteUnion (D.atlas.algebraicAtypical F.regular) := by
  refine ⟨D.atlas.exists_factor_of_rank_le_two B.smooth hg hl hr,?_⟩
  intro T _ _ m N F hd
  exact factoredZilberPink_small_or_full B D z Γ hg hl F hd (.inl (by omega))

end
end ZilberPink.Coordinates
