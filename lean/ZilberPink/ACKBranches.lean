import ZilberPink.ACKProjection
import ZilberPink.CompactArcs

/-!
# Local arc coverings over the parameter line

Over an individual value the fiber is finite.
Over nearby distinct parameters use the holomorphic
branches of the cyclic pullback.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection

open Set Filter Energy.Hermitian
open scoped Topology

variable {T : Type} [TopologicalSpace T] {n : ℕ} {N : ProjectiveModel T n}
    {P : Finset ℂ} (G : N.CurveProjection P)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : T → E} {U : Set T} {b : E}

theorem eventually_eq_of_finite {F : Type*} [TopologicalSpace F] [T1Space F] {S : Set F}
    (h : S.Finite) (x : F) : ∀ᶠ y in 𝓝 x, y ∈ S → y = x := by
  have hn : x ∉ S \ {x} := by simp
  filter_upwards [(h.subset diff_subset).isClosed.isOpen_compl.mem_nhds hn] with y hy hm
  exact not_not.mp (fun hne => hy ⟨hm,hne⟩)

def ArcTest (N : ProjectiveModel T n) (q : T → E) (U : Set T) (b : E) : Prop :=
  ∀ F : ℂ → T, (∀ t ∈ finiteEnd 0 1, N.HolomorphicCurveAt F t) →
    ∃ c : ℂ → E, AnalyticAt ℂ c 0 ∧ c 0 = b ∧ (∀ᶠ t in 𝓝 0, c t ∈ insert b (q '' U)) ∧
      ∀ᶠ t in 𝓝 ((0:ℂ),b), t.1 ≠ 0 → F t.1 ∈ U → q (F t.1) = t.2 → c t.1 = t.2

theorem local_arcs {g : ℂ → ℂ} {p : ℂ} (hg : ∀ᶠ t in 𝓝[≠] p, AnalyticAt ℂ g t ∧ g t ∉ P)
    (ha : ArcTest N q U b) :
    ∃ (ι : Type) (_ : Finite ι) (c : ι → ℂ → E), (∀ i, AnalyticAt ℂ (c i) 0) ∧ (∀ i, c i 0 = b) ∧
      (∀ i, ∀ᶠ z in 𝓝 0, c i z ∈ insert b (q '' U)) ∧
      ∀ W ∈ 𝓝 (0 : ℂ), ∀ᶠ t in 𝓝 (p,b), t.2 ∈ insert b (q '' {y ∈ U | AffineLine.coord (G.f y) = g t.1}) →
        ∃ i, ∃ z ∈ W, c i z = t.2 := by
  classical
  obtain ⟨I,hI,F,hF,hcov⟩ := G.exists_branches hg
  letI := hI
  choose c hc h₀ hu he using fun i => ha (F i) (hF i)
  let C := fun i : Option I => i.elim (fun _ : ℂ => b) c
  refine ⟨Option I,inferInstance,C,?_,?_,?_,fun W hW => ?_⟩
  · rintro (_|i)
    · exact analyticAt_const
    exact hc i
  · rintro (_|i)
    · exact rfl
    exact h₀ i
  · rintro (_|i)
    · exact .of_forall (fun _ => mem_insert _ _)
    exact hu i
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp (eventually_all.mpr he)
  have hV : (A ∩ W) \ {0} ∈ 𝓝[≠] (0:ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hA hW)) self_mem_nhdsWithin
  have ht := eventually_nhdsWithin_iff.mp (hcov _ hV)
  have hb := eventually_eq_of_finite ((G.finite_fiber (g p)).image q) b
  filter_upwards [(continuous_fst.tendsto (p,b)).eventually ht,(continuous_snd.tendsto (p,b)).eventually hB,
    (continuous_snd.tendsto (p,b)).eventually hb] with t ht hB hb hx
  rcases hx with he | ⟨y,⟨hy,hg⟩,he⟩
  · exact ⟨none,0,mem_of_mem_nhds hW,he.symm⟩
  by_cases hp : t.1 = p
  · rw [hp] at hg
    exact ⟨none,0,mem_of_mem_nhds hW,(hb ⟨y,hg,he⟩).symm⟩
  obtain ⟨i,z,⟨⟨hz,hz'⟩,hn⟩,rfl⟩ := ht hp y hg
  exact ⟨some i,z,hz',hab (show (z,t.2) ∈ A ×ˢ B from ⟨hz,hB⟩) i hn hy he⟩

end ZilberPink.Coordinates.ProjectiveModel.CurveProjection
