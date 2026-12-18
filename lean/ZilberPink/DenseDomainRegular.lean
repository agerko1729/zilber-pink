import ZilberPink.ClosedDomainSingular
import ZilberPink.TorsionFreeDomain
import ZilberPink.MinimalStabilizer

/-!
# Regular flags in the chosen domain quotient

Minimize the stabilizer order locally. Even if it is nontrivial,
it makes no identifications between distinct nearby flags in the
domain. At this point the local coordinates descend unchanged.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter DomainQuotient PolarizedQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
include hs

theorem dense_regular_hodge
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hI : ∀ e ∈ Γ, e.integral) (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z)) :
    Dense {p : DomainQuotient Γ (V.hodgeDomain z) | Regular univ p (V.data.a (whole X)).toNat} := by
  classical
  intro x
  apply mem_closure_iff.mpr
  intro U ho hx
  let D := V.hodgeDomain z
  obtain ⟨B, rfl⟩ := surjective_project x
  have hn : ∃ m, ∃ C : D, project (Γ := Γ) C ∈ U ∧ Nat.card (flagStabilizer Γ C.val) = m :=
    ⟨_, B, hx, rfl⟩
  obtain ⟨C, hc, hm⟩ := Nat.find_spec hn
  have hd := V.hodgeDomain_locallySaturated hQ hN hs
  have hh := (V.isOpenQuotientMap_hodgeDomain hQ hN hs).continuous.continuousAt (ho.mem_nhds hc)
  change project ⁻¹' U ∈ 𝓝 C at hh
  rw [nhds_subtype] at hh
  obtain ⟨T, hT, hsub⟩ := mem_comap.mp hh
  have he : LocallySeparated (PolarizedQuotient.mk Γ '' D) C.val := by
    apply locallySeparated_of_min hQ hI
    filter_upwards [hd C.val C.property, hT] with F hF hf hq
    let A : D := ⟨F, hF hq⟩
    rw [hm]
    exact Nat.find_min' hn ⟨A, hsub (a := A) hf, rfl⟩
  exact ⟨project C, hc, regular_univ_of_locallySeparated hQ hd C he (V.hodgeDomain_regular hs z C)⟩

variable (hΓ : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel hs z Γ)
include hΓ hl

theorem dense_regular_domain :
    Dense {p : DomainQuotient Γ (V.hodgeDomain z) | Regular univ p (V.data.a (whole X)).toNat} := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let E := P.identification.homeo
  have hd := (P.lattice.variation hs).dense_regular_hodge hs P.isometry P.integral P.normalizes
  rw [P.lattice.data_eq hs] at hd
  intro x
  apply mem_closure_iff.mpr
  intro U ho hx
  obtain ⟨_, ⟨y, hy, rfl⟩, hr⟩ := mem_closure_iff.mp (hd (E x)) (E '' U) (E.isOpenMap U ho)
    (mem_image_of_mem E hx)
  exact ⟨y, hy, (P.acts.regular_iff (image_univ_of_surjective E.surjective) rfl).mpr hr⟩

theorem domainSingular_preimage_ne_univ_of_dense
    (hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ) :
    V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ ≠ univ := by
  let y := V.hodgePeriodMap hΓ hs (M.point z)
  obtain ⟨x, _, hx⟩ := mem_closure_iff.mp (V.dense_regular_domain hs hΓ hl y) univ isOpen_univ (mem_univ _)
  have hm : x ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) := by rw [hd]; exact mem_univ _
  obtain ⟨p, hp, hr⟩ := ((mem_closure_iff_frequently.mp hm).and_eventually
    (V.eventually_regular_domain hs hΓ hl isClosed_univ hx)).exists
  rw [V.hodgePeriodImage_eq hΓ hs] at hp
  obtain ⟨u, _, rfl⟩ := hp
  intro he
  have hb : V.chosenPeriodMap hΓ (M.value u) ∈ V.hodgeSingular hΓ := by
    change M.value u ∈ V.chosenPeriodMap hΓ ⁻¹' V.hodgeSingular hΓ
    rw [he]
    exact mem_univ _
  rw [V.mem_hodgeSingular_iff hΓ hs, M.point_value, hd] at hb
  exact hb ⟨_, hr (mem_univ _)⟩

end ZilberPink.Coordinates.Variation
