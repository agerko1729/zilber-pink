import ZilberPink.BBTIndexProjection
import ZilberPink.BBTExistLevel
import ZilberPink.BBTQuasiModular
import ZilberPink.RemarkingLevel
import ZilberPink.RemarkingData

/-!
# Branched modular projection at any prescribed rank-two arithmetic level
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
