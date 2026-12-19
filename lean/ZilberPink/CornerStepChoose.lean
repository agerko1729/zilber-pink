import ZilberPink.CornerStepBasis
import ZilberPink.CornerStepPairs

/-! # Selecting adapted blocks at a corner and on a translated face -/

namespace ZilberPink.Coordinates.JointCusp

open NormedSpace Module WeightEstimate Matrix Corner
open scoped Topology

variable {r k d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {M B : Mat r} {D : Chains M}
    {S : FaceSystem N} {T : List (Finset (Fin k))}
    {b : Basis (Fin r) ℂ (Vec r)} {m : Fin r → Finset (Fin k) → ℤ}

theorem Pencils.exists_pick (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    (hb : S.Adapted T b m) (p : ℤ) : ∃ P : Pick a p (F 0), S.Adapted T P.c m := by
  obtain ⟨c,s,hc,hs⟩ := h.exists_step_basis hn hF hb p
  obtain ⟨P,rfl⟩ := pick_of_step hF.det hs
  exact ⟨P,hc⟩

theorem Corner.pick_on_ray (h : D.LimitFiltration w a B) (hr : M.map (starRingEnd ℂ) = M)
    {l : Fin r → ℤ} (hb : Filtered.AdaptedBasis b D.level l) (p : ℤ) :
    ∃ P : Pick a p B, Filtered.AdaptedBasis P.c D.level l := by
  let E := h.mixed
  let A := {i : ℤ × ℤ | p ≤ i.2}
  have he : stepSpace a B p = (E.cut A).range := by
    change E.F p = _
    rw [E.F_eq]
    exact le_antisymm (fun x hx => ⟨x,E.cut_id hx⟩) (by rintro _ ⟨x,rfl⟩;exact E.cut_mem _ _)
  obtain ⟨c,s,hc,hs⟩ := project_basis b (E.cut A) (fun x => E.cut_id (E.cut_mem _ _))
  obtain ⟨P,rfl⟩ := pick_of_step h.det (he.trans hs)
  refine ⟨P,hb.change D.level_mono fun i => ?_⟩
  have hu := hb.column i
  have hh := h.morphism hr (fun _ _ hv => D.lowers_level _ hv) h.lower
  have hv := hh.cut_level A D _ hu
  rcases hc i with he|he
  · rw [he];exact hv
  rw [he];exact Submodule.sub_mem _ hu hv

noncomputable def Corner.degree (S : FaceSystem N) (w : ℤ) (a : Fin r → ℤ) (p : ℤ) (B : Mat r) (I : Finset (Fin k)) :=
  exponent (S.chains I) w a p B

theorem Corner.exponent_eq {M' B' : Mat r} (E : Chains M') (h : ∀ p j, D.stepDim a B p j = E.stepDim a B' p j)
    (w p : ℤ) : exponent D w a p B = exponent E w a p B' := by
  have he (q) : D.mass (stepSpace a B q) = E.mass (stepSpace a B' q) :=
    D.mass_congr E (fun j => congrArg₂ (·-·) (h q j) (h q (j-1)))
  simp only [exponent,he]

end ZilberPink.Coordinates.JointCusp
