import ZilberPink.ComplexGerms
import ZilberPink.RegularGerm

/-!
# Local analytic projections with recoverable vertical parameters

The equations contain the projection from a prescribed compact set
of parameters and imply existence of some lifted parameter.
-/

namespace ZilberPink.ComplexGerms

open Filter Module Set
open scoped Topology

variable {E V F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]

theorem ZerosAt.finiteDimensional {f : E → F} {a : E} (h : AnalyticAt ℂ f a) : ZerosAt {x | f x = 0} a := by
  classical
  let b := finBasis ℂ F
  let q := fun i => (b.coord i).toContinuousLinearMap ∘ f
  refine ⟨Finset.univ.image q,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ((b.coord i).toContinuousLinearMap.analyticAt _).comp h
  refine Eventually.of_forall fun x => ?_
  simp only [mem_setOf_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies]
  constructor
  · intro he i; simp [q,he]
  intro he
  apply b.repr.injective
  rw [map_zero]
  exact Finsupp.ext fun i => @he i

theorem zeros_compact_projection {g : E × V → F} {S : Set (E × V)}
    (hg : ∀ b, AnalyticAt ℂ g (0,b)) (hq : ∀ b, ZerosAt S (0,b))
    (hr : ∀ b, g (0,b) = 0 → ∃ u : E → V, AnalyticAt ℂ u 0 ∧ u 0 = b ∧
      ∀ᶠ y in 𝓝 ((0:E),b), g y = 0 → u y.1 = y.2) {K : Set V} (hK : IsCompact K) :
    ∃ A : Set E, ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0,
      (∀ b ∈ K, g (x,b) = 0 → (x,b) ∈ S → x ∈ A) ∧ (x ∈ A → ∃ b, g (x,b) = 0 ∧ (x,b) ∈ S) := by
  classical
  have aux (b : V) : ∃ A : Set E, ZerosAt A 0 ∧ (∀ x ∈ A, ∃ c, g (x,c) = 0 ∧ (x,c) ∈ S) ∧
      ∀ᶠ y in 𝓝 ((0:E),b), g y = 0 → y ∈ S → y.1 ∈ A := by
    by_cases hb : g (0,b) = 0
    · obtain ⟨u,hu,hu',he⟩ := hr b hb
      let t := fun x => (x,u x)
      have ht : AnalyticAt ℂ t 0 := analyticAt_id.prod hu
      have ht' : t 0 = (0,b) := by simp only [t,hu']
      refine ⟨_,(ZerosAt.finiteDimensional ((hg b).comp_of_eq ht ht')).inter
        ((hq b).preimage ht ht'),fun x hx => ⟨u x,hx⟩,?_⟩
      filter_upwards [he] with y he h₁ h₂
      change g (y.1,u y.1) = 0 ∧ (y.1,u y.1) ∈ S
      rw [he h₁,Prod.eta]
      exact ⟨h₁,h₂⟩
    exact ⟨∅,ZerosAt.empty,fun _ h => h.elim,((hg b).continuousAt.eventually_ne hb).mono fun _ h he => (h he).elim⟩
  choose A hA he hu using aux
  choose U hU W hW hf using fun b => mem_nhds_prod_iff.mp (hu b)
  obtain ⟨L,_,hL⟩ := hK.elim_nhds_subcover W fun b _ => hW b
  refine ⟨⋃ b ∈ L, A b,ZerosAt.biUnion L A (fun b _ => hA b),?_⟩
  have hh : ∀ᶠ x in 𝓝 (0:E), ∀ b ∈ L, x ∈ U b := (eventually_all_finset _).mpr fun b _ => hU b
  filter_upwards [hh] with x hx
  constructor
  · intro b hb h₁ h₂
    obtain ⟨c,hc,hb⟩ := mem_iUnion₂.mp (hL hb)
    exact mem_iUnion₂.mpr ⟨c,hc,hf c (show (x,b) ∈ U c ×ˢ W c from ⟨hx c hc,hb⟩) h₁ h₂⟩
  intro h
  obtain ⟨b,_,hb⟩ := mem_iUnion₂.mp h
  exact he b x hb

theorem equations_compact_projection {g : E × V → F} {q : E × V → G}
    (hg : ∀ b, AnalyticAt ℂ g (0,b)) (hq : ∀ b, AnalyticAt ℂ q (0,b))
    (hr : ∀ b, g (0,b) = 0 → ∃ u : E → V, AnalyticAt ℂ u 0 ∧ u 0 = b ∧
      ∀ᶠ y in 𝓝 ((0:E),b), g y = 0 → u y.1 = y.2) {K : Set V} (hK : IsCompact K) :
    ∃ A : Set E, ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0,
      (∀ b ∈ K, g (x,b) = 0 → q (x,b) = 0 → x ∈ A) ∧ (x ∈ A → ∃ b, g (x,b) = 0 ∧ q (x,b) = 0) := by
  exact zeros_compact_projection hg (fun b => ZerosAt.finiteDimensional (hq b)) hr hK

end ZilberPink.ComplexGerms
