import ZilberPink.TraceEvidenceBranch
import ZilberPink.SpinGraphPlane
import ZilberPink.AAGCurveProjection
import ZilberPink.UFImageDimension
import ZilberPink.SPDimension

/-!
# Algebraic germs from actual covering curves
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

open AffineLine SpinSquare
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (G : M.CurveProjection P) {g : X → ℂ}

def Scalar (M : ProjectiveModel X n) (g : X → ℂ) :=
  M.RegularInCharts (model ∅) (fun x => AffineLine.of (g x) (by simp))

private theorem plane_dim (Q : Finset ℂ) : sdim (whole (Plane.Pair Q ∅)) = 2 := by
  rw [← (model Q).productVariety_whole (model ∅),(model Q).sdim_productVariety,sdim_whole,sdim_whole]
  rfl

private theorem proper_plane (Y : Subvariety (Plane.Pair P ∅)) (he : sdim Y ≤ 1) :
    ∃ p : Plane.Poly, p ≠ 0 ∧ (Y : Set (Plane.Pair P ∅)) ⊆ Plane.zeros p := by
  obtain ⟨y,hy⟩ : ∃ y, y ∉ (Y : Set (Plane.Pair P ∅)) := by
    by_contra! hd
    have hh : Y = whole _ := SetLike.ext' (eq_univ_of_forall hd)
    rw [hh,plane_dim] at he
    omega
  obtain ⟨p,hp,hne⟩ := Plane.separate Y.isClosed hy
  exact ⟨p,fun hu => hne (by simp [Plane.zeros,hu]),hp⟩

private theorem pair_poly [IrreducibleSpace X] {f : X → Plane.Pair P ∅}
    (hf : M.RegularInCharts (Plane.M P ∅) f) (hv : sdim (whole X) = 1) :
    ∃ p : Plane.Poly, p ≠ 0 ∧ ∀ x, f x ∈ Plane.zeros p := by
  let Y := hf.imageClosure (whole X)
  have he : sdim Y ≤ 1 := (hf.sdim_imageClosure_le (whole X)).trans_eq hv
  obtain ⟨p,hp,hn⟩ := proper_plane Y he
  refine ⟨p,hp,fun x => ?_⟩
  have ht : f x ∈ (Y : Set (Plane.Pair P ∅)) := subset_closure ⟨x,mem_univ _,rfl⟩
  exact hn ht

theorem Scalar.equation [IrreducibleSpace X] (h : Scalar M g) :
    ∃ p : Plane.Poly, p ≠ 0 ∧ ∀ x, MvPolynomial.eval ![coord (G.f x),g x] p = 0 := by
  have hv : sdim (whole X) = 1 := by simp only [sdim,← G.smooth.eq_height,Nat.cast_one]
  unfold Scalar at h
  obtain ⟨p,hp,he⟩ := pair_poly (P:=P) (G.regular.segreMk h) hv
  exact ⟨p,hp,he⟩

def SectionAt (s : ℂ → X) (t : ℂ) : Prop :=
  ContinuousAt (M.point ∘ s) t ∧ ∀ᶠ z in 𝓝 t, coord (G.f (s z)) = z

theorem Scalar.algebraicGerm [IrreducibleSpace X] {t : ℂ} {s : ℂ → X}
    (h : Scalar M g) (hs : SectionAt G s t) : AlgebraicGerm (g ∘ s) t := by
  obtain ⟨p,hp,he⟩ := h.equation G
  refine ⟨?_,p,hp,hs.2.mono fun z hz => ?_⟩
  · obtain ⟨b,hb,hl⟩ := G.local_form (s t)
    rw [hs.2.self_of_nhds] at hb
    have hu := (M.eventually_point_iff (s t) (fun y => M.chart G.j (M.value y) =
      b (coord (G.f (M.value y))))).mpr hl
    have hchart : AnalyticAt ℂ (M.chart G.j ∘ s) t := by
      apply hb.congr
      filter_upwards [hs.1.eventually hu,hs.2] with z h₁ h₂
      exact (h₁.trans (congrArg b h₂)).symm
    let H := fun y => (AffineLine.of (g y) (by simp) : Space ∅)
    obtain ⟨V,j,q,u,ho,hv,hq⟩ := h.source_chart (G.coord_ne (s t))
    have hV : ∀ᶠ z in 𝓝 t, s z ∈ V :=
      (M.continuous_value.continuousAt.comp_of_eq hs.1 rfl).eventually (ho.eventually_mem hv)
    have hT (k : Fin 2) : AnalyticAt ℂ (fun z => (model ∅).chart j (H (s z)) k) t := by
      have ha (Q : MvPolynomial (Fin n) ℂ) :=
        AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hchart) Q
      exact ((ha (q k)).div (ha (u k)) ((hq _ hv).2.2 k).1).congr
        (hV.mono fun z hz => ((hq _ hz).2.2 k).2.symm)
    have hne : (model ∅).chart j (H (s t)) 0 ≠ 0 :=
      div_ne_zero one_ne_zero (hq _ hv).2.1
    apply ((hT 1).div (hT 0) hne).congr
    filter_upwards [hV] with z hz
    let a := (model ∅).rep (H (s z)) j
    have hn : a ≠ 0 := (hq _ hz).2.1
    change g (s z) / a / (1/a) = g (s z)
    field_simp
  simpa only [Function.comp_apply,hz] using he (s z)

end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
