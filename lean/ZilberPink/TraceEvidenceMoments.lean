import ZilberPink.TraceEvidenceCell
import ZilberPink.TraceEvidenceSegment
import ZilberPink.TraceEvidenceNet
import ZilberPink.FirstMonodromyCriterion

/-!
# Ordinary segment periods as a linear test for a global solution
-/

/-!
## Analytic gluing tested at one point per overlap
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Cell

theorem along (C : Cell P A) (hB : AnalyticOnNhd ℂ B (punctured P))
    (hF : ∀ t ∈ C.disk, SolvesAt A B F t) {b : ℂ} (hb : b ∈ C.disk) :
    moment C.U B C.a b = pull (C.U b) (F b) - pull (C.U C.a) (F C.a) := by
  have hm (s : ℝ) (hs : s ∈ Icc 0 1) := path_mem (convex_ball _ _) C.mem hb hs
  exact moment_eq (fun s hs => C.fund _ (hm s hs)) (fun s hs => (hB _ (C.avoids (hm s hs))).continuousAt)
    (fun s hs => hF _ (hm s hs))

theorem agree {G : ℂ → Mat r} (C D : Cell P A) (hB : AnalyticOnNhd ℂ B (punctured P))
    (hF : ∀ t ∈ C.disk, SolvesAt A B F t) (hG : ∀ t ∈ D.disk, SolvesAt A B G t)
    {a : ℂ} (ha : a ∈ C.disk ∩ D.disk) (he : F a = G a) : EqOn F G (C.disk ∩ D.disk) := by
  intro b hb
  have hm (s : ℝ) (hs : s ∈ Icc 0 1) := path_mem ((convex_ball _ _).inter (convex_ball _ _)) ha hb hs
  have hu (s : ℝ) (hs : s ∈ Icc 0 1) := C.fund _ (hm s hs).1
  have h (s : ℝ) (hs : s ∈ Icc 0 1) := (hB _ (C.avoids (hm s hs).1)).continuousAt
  have hf := moment_eq hu h (fun s hs => hF _ (hm s hs).1)
  have hg := moment_eq hu h (fun s hs => hG _ (hm s hs).2)
  rw [he,hg] at hf
  exact pull_injective (C.fund b hb.1).1 (sub_left_inj.mp hf.symm)

end Cell
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

/-! ## The moment criterion for a solution -/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Net

variable {x : punctured P} (N : Net P A x)

def entry (e : N.Edge) (v : N.Vertex) : Mat r →ₗ[ℂ] Mat r :=
  pull ((N.node e).val.U (N.loc v))

def boundary : (N.Vertex → Mat r) →ₗ[ℂ] (N.Edge → Mat r) :=
  LinearMap.pi fun e => (N.entry e (N.target e)).comp (LinearMap.proj (N.target e)) -
    (N.entry e (N.source e)).comp (LinearMap.proj (N.source e))

def moments (B : ℂ → Mat r) (e : N.Edge) : Mat r :=
  moment (N.node e).val.U B (N.loc (N.source e)) (N.loc (N.target e))

theorem moments_of_solution (hb : AnalyticOnNhd ℂ B (punctured P)) (hf : Solution P A B F) :
    N.boundary (F ∘ N.loc) = N.moments B :=
  funext fun e => ((N.node e).val.along hb (fun t ht => hf t ((N.node e).val.avoids ht)) (N.target_mem e)).symm

theorem local_of_moments (hb : AnalyticOnNhd ℂ B (punctured P)) (h : N.moments B ∈ N.boundary.range) :
    ∃ G : ℂ → Mat r, ∀ i : N.Node, ∀ t ∈ i.val.disk, ∀ᶠ z in 𝓝 t, SolvesAt A B G z := by
  classical
  obtain ⟨v,hv⟩ := h
  choose F hf h₀ using fun i : N.Node => i.val.solve hb (v (.inl i))
  have he (e : N.Edge) : F (N.node e) (N.b e.1) = v (.inr e.1) := by
    let i := N.node e
    let b := N.b e.1
    have ht : b ∈ i.val.disk := N.target_mem e
    have he := congrFun hv e
    change pull (i.val.U b) (v (.inr e.1)) - pull (i.val.U i.val.a) (v (.inl i)) =
      moment i.val.U B i.val.a b at he
    rw [i.val.along hb (hf i) ht,h₀] at he
    exact pull_injective (i.val.fund b ht).1 (sub_left_inj.mp he.symm)
  have hag (i j : N.Node) (t : ℂ) (hi : t ∈ i.val.disk) (hj : t ∈ j.val.disk) : F i t = F j t := by
    let p : N.Meet := ⟨(i,j),t,hi,hj⟩
    exact i.val.agree j.val hb (hf i) (hf j) (N.b_spec p).1
      ((he (p,true)).trans (he (p,false)).symm) ⟨hi,hj⟩
  let G := fun t : ℂ => if h : ∃ i : N.Node, t ∈ i.val.disk then F h.choose t else 0
  have hG (i : N.Node) (t : ℂ) (ht : t ∈ i.val.disk) : G t = F i t := by
    have h : ∃ j : N.Node, t ∈ j.val.disk := ⟨i,ht⟩
    simp only [G,dif_pos h]
    exact hag _ _ _ h.choose_spec ht
  refine ⟨G,fun i t ht => ?_⟩
  filter_upwards [isOpen_ball.eventually_mem ht] with u hu
  have hh : G =ᶠ[𝓝 u] F i := (isOpen_ball.eventually_mem hu).mono (hG i)
  unfold SolvesAt
  rw [hh.self_of_nhds]
  exact (hf i u hu).congr_of_eventuallyEq hh

theorem solution_iff_moments (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P)) :
    (∃ F, Solution P A B F) ↔ N.moments B ∈ N.boundary.range := by
  refine ⟨fun ⟨F,hf⟩ => ⟨_,N.moments_of_solution hb hf⟩,fun h => ?_⟩
  obtain ⟨G,hg⟩ := N.local_of_moments hb h
  have hF : Framed P A B x.val (G x.val) := by
    rw [framed_iff_loopCriterion ha hb,loopCriterion_iff_fixed ha hb,N.generates.fixed]
    intro γ hγ
    have he : Along (SolvesAt A B) γ (fun s => G (γ s).val) := by
      intro t
      obtain ⟨C,hC,ht⟩ := N.covers γ hγ t
      exact ⟨G,hg ⟨C,hC⟩ _ ht,Eventually.of_forall fun _ => rfl⟩
    simpa only [γ.source,γ.target] using (solutionTable ha hb).endpoint he
  exact ⟨hF.choose,hF.choose_spec.1⟩

end Net
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
