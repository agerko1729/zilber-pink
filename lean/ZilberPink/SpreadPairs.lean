import ZilberPink.GenericFibers
import ZilberPink.PGAmbientGraph
import ZilberPink.SPArithmetic
import ZilberPink.GOCoordinates

/-!
# Pairs with coincident coordinates

The diagonal point lies outside the Zariski closure of the
collision locus exactly when the specified coordinates distinguish
points in a classical neighborhood.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Topology
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)

theorem closure_points_of_locallyClosed {S : Set X} (hs : IsLocallyClosed S) :
    closure (M.value ⁻¹' S) = M.value ⁻¹' closure S := by
  refine Subset.antisymm (closure_minimal (preimage_mono subset_closure)
    (isClosed_closure.preimage M.continuous_value)) ?_
  intro x hx
  haveI := M.noetherian
  obtain ⟨U,A,hU,hA,rfl⟩ := hs
  obtain ⟨B,hB,hc,hr,ha⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hA
  let C := {Y ∈ B | ¬ Y ⊆ Uᶜ}
  have hm : U ∩ A ⊆ ⋃₀ C := by
    rintro y ⟨hy,hz⟩
    rw [ha] at hz
    obtain ⟨Z,hZ,hw⟩ := hz
    exact ⟨Z,⟨hZ,fun h => h hw hy⟩,hw⟩
  have hcl : IsClosed (⋃₀ C) := by
    rw [sUnion_eq_biUnion]
    exact (hB.subset (show C ⊆ B from fun _ h => h.1)).isClosed_biUnion fun _ h => hc _ h.1
  obtain ⟨Z,⟨hZ,hn⟩,hxZ⟩ := closure_minimal hm hcl hx
  let Y : Subvariety X := ⟨Z,hr _ hZ,hc _ hZ⟩
  apply closure_mono (s := M.value ⁻¹' ((Y : Set X) \ Uᶜ)) ?_ ?_
  · intro z hz
    exact ⟨not_not.mp hz.2,ha.symm ▸ mem_sUnion_of_mem hz.1 hZ⟩
  rw [M.closure_diff hU.isClosed_compl hn]
  exact hxZ

def collisions (S : Set X) (j : Fin n) (q : Fin d → Fin n) : Set (M.Product M) :=
  {t | t.fst ∈ S ∧ t.snd ∈ S ∧ M.rep t.fst j ≠ 0 ∧ M.rep t.snd j ≠ 0 ∧
    M.chart j t.fst ∘ q = M.chart j t.snd ∘ q ∧ t.fst ≠ t.snd}

theorem locallyClosed_collisions {S : Set X} (hs : IsLocallyClosed S) (j : Fin n) (q : Fin d → Fin n) :
    IsLocallyClosed (M.collisions S j q) := by
  let K := M.segre M
  let L := fun i : Fin d => (LinearMap.proj (Segre.index (q i) j) : Vec (n*n) →ₗ[ℂ] ℂ) -
    LinearMap.proj (Segre.index j (q i))
  let A := ⋂ i : Fin d, {t | L i (K.rep t) = 0}
  let U := {t | K.rep t (Segre.index j j) ≠ 0} ∩ {t : M.Product M | t.fst = t.snd}ᶜ
  have he : M.collisions S j q = (Product.fst ⁻¹' S ∩ Product.snd ⁻¹' S) ∩ (U ∩ A) := by
    ext t
    have hz (h₁ : M.rep t.fst j ≠ 0) (h₂ : M.rep t.snd j ≠ 0) :
        M.chart j t.fst ∘ q = M.chart j t.snd ∘ q ↔ t ∈ A := by
      simp only [A,mem_iInter,mem_setOf_eq,L,LinearMap.sub_apply,LinearMap.proj_apply,K,segre_rep_index,
        sub_eq_zero,funext_iff,Function.comp_apply,chart,div_eq_div_iff h₁ h₂,mul_comm]
    simp only [collisions,mem_setOf_eq,U,mem_inter_iff,mem_preimage,mem_compl_iff,K,segre_nonzero_iff]
    exact ⟨fun ⟨h,k,u,v,e,l⟩ => ⟨⟨h,k⟩,⟨⟨u,v⟩,l⟩,(hz u v).mp e⟩,
      fun ⟨⟨h,k⟩,⟨⟨u,v⟩,l⟩,e⟩ => ⟨h,k,u,v,(hz u v).mpr e,l⟩⟩
  rw [he]
  apply ((hs.preimage (M.regular_fst M).continuous).inter (hs.preimage (M.regular_snd M).continuous)).inter
  exact ⟨U,A,(K.isOpen_chartDomain _).inter M.isClosed_segre_diagonal.isOpen_compl,
    isClosed_iInter fun i => K.isClosed_rep_ker (L i),rfl⟩

variable {M} {S : Set X} {j : Fin n} {q : Fin d → Fin n}

theorem StableOverAlgebraics.mapsTo_collisions (hM : M.StableOverAlgebraics) (σ : ArithmeticAut)
    (hs : MapsTo (hM.act σ) S S) :
    MapsTo ((M.stableOverAlgebraics_segre M hM hM).act σ) (M.collisions S j q) (M.collisions S j q) := by
  rintro t ⟨h,k,u,v,e,l⟩
  obtain ⟨u',he⟩ := hM.chart_act σ u
  obtain ⟨v',hf⟩ := hM.chart_act σ v
  rw [M.act_segre M hM hM]
  refine ⟨hs h,hs k,u',v',?_,(hM.act σ).injective.ne l⟩
  change M.chart j (hM.act σ t.fst) ∘ q = M.chart j (hM.act σ t.snd) ∘ q
  rw [he,hf,Function.comp_assoc,Function.comp_assoc,e]

variable (M)

theorem notMem_collisionClosure_iff (hs : IsLocallyClosed S) (x : X) (hj : M.rep x j ≠ 0) :
    Product.mk x x ∉ closure (M.collisions S j q) ↔
      ∃ U ∈ 𝓝 (M.chart j x), ∀ t ∈ M.collisions S j q, M.chart j t.fst ∈ U → M.chart j t.snd ∉ U := by
  let K := M.segre M
  let a : M.Product M := ⟨x,x⟩
  let b := M.chart j x
  have hk : K.rep a (Segre.index j j) ≠ 0 := (M.segre_nonzero_iff M).mpr ⟨hj,hj⟩
  have he : K.chart (Segre.index j j) a = Segre.tensor b b := M.segre_chart M _ _ _
  constructor
  · intro h
    obtain ⟨W,hW,hw⟩ := (K.near_of_isOpen isClosed_closure.isOpen_compl h).in_chart hk
    have hc : Continuous (fun u : Vec n × Vec n => Segre.tensor u.1 u.2) :=
      continuous_pi fun i => ((continuous_apply (finProdFinEquiv.symm i).1).comp continuous_fst).mul
        ((continuous_apply (finProdFinEquiv.symm i).2).comp continuous_snd)
    rw [he] at hW
    obtain ⟨U,hU,V,hV,hv⟩ := mem_nhds_prod_iff.mp (hc.tendsto (b,b) hW)
    refine ⟨U ∩ V,inter_mem hU hV,fun t ht hu hv' => ?_⟩
    apply hw t ((M.segre_nonzero_iff M).mpr ⟨ht.2.2.1,ht.2.2.2.1⟩) _ (subset_closure ht)
    rw [show K = M.segre M from rfl,segre_chart]
    exact hv (show (M.chart j t.fst,M.chart j t.snd) ∈ U ×ˢ V from ⟨hu.1,hv'.2⟩)
  rintro ⟨U,hU,hu⟩ h
  have hx : K.point a ∈ closure (K.value ⁻¹' M.collisions S j q) := by
    rw [K.closure_points_of_locallyClosed (M.locallyClosed_collisions hs j q)]
    exact h
  have hv : ∀ᶠ t in 𝓝 (M.point x), M.chart j (M.value t) ∈ U :=
    (M.eventually_point_iff x _).mpr ⟨j,hj,U,hU,fun _ _ h => h⟩
  have h₁ := ((M.regular_fst M).onPoints.continuous.tendsto (K.point a)).eventually hv
  have h₂ := ((M.regular_snd M).onPoints.continuous.tendsto (K.point a)).eventually hv
  obtain ⟨t,ht,hu',hv'⟩ := ((mem_closure_iff_frequently.mp hx).and_eventually (h₁.and h₂)).exists
  exact hu _ ht hu' hv'

end ZilberPink.Coordinates.ProjectiveModel
